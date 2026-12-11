"""
ScreenCast — трансляция экрана компьютера на телевизор по Wi-Fi.

Два режима:
  * ТВ-приложение ScreenCast TV получает настоящее видео H.265/H.264
    (до 4K 60 к/с, кодирование на видеокарте через ffmpeg).
  * Любой браузер телевизора может открыть ссылку и получить видео H.264
    (до 1080p 60 к/с; больше: добавьте к ссылке ?caps=3840x2160@60).
    Браузеры без поддержки видео получают запасной поток из JPEG-кадров.

Установка (один раз):
    pip install mss pillow
Нужен ffmpeg: положите ffmpeg.exe рядом с программой (в готовом ScreenCast.exe он уже внутри).
Запуск:
    python screen_cast.py
"""

import atexit
import io
import math
import os
import queue
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import mss
from PIL import Image

IS_WIN = sys.platform.startswith("win")
NO_WINDOW = 0x08000000 if IS_WIN else 0  # не показывать чёрное окно ffmpeg

# ---------------------------------------------------------------- пресеты
# (название, подпись, ширина, высота, к/с) — «коробка», в которую вписывается экран
PRESETS = [
    ("Экономно", "720p · 30 к/с", 1280, 720, 30),
    ("Баланс", "1080p · 60 к/с", 1920, 1080, 60),
    ("Чётко", "1440p · 60 к/с", 2560, 1440, 60),
    ("4K 60", "4K · 60 к/с", 3840, 2160, 60),
]
# лестница, по которой качество снижается, если ТВ или ПК не тянут
LADDER = [(3840, 2160, 60), (3840, 2160, 30), (2560, 1440, 60), (2560, 1440, 30),
          (1920, 1080, 60), (1920, 1080, 30), (1280, 720, 30)]
SOFTWARE_LIMIT = (1920, 1080, 60)  # кодирование процессором выше не тянет


def label(w, h, f):
    name = "4K" if h >= 2160 else f"{h}p"
    return f"{name} · {f} к/с"


class State:
    def __init__(self):
        self.cond = threading.Condition()
        self.frame = None
        self.counter = 0
        self.viewers = 0      # зрители JPEG-потока (браузер)
        self.tv_viewers = 0   # зрители видеопотока (ТВ-приложение)
        self.running = False
        self.fps = 15
        self.quality = 70
        self.width = 1280
        self.monitor = 1
        self.preset = 3
        self.preset_ver = 0
        self.gen = 0  # номер запуска: старые циклы после перезапуска сами завершаются
        self.live_info = ""
        self.note = ""
        self.last_error = ""
        self.audio_on = True       # передавать звук компьютера
        self.audio_error = ""

    def publish(self, data):
        with self.cond:
            self.frame = data
            self.counter += 1
            self.cond.notify_all()

    def wait_frame(self, last, timeout=2.0):
        with self.cond:
            if self.counter == last:
                self.cond.wait(timeout)
            return self.frame, self.counter


state = State()

# ---------------------------------------------------------------- ffmpeg
def find_ffmpeg():
    name = "ffmpeg.exe" if IS_WIN else "ffmpeg"
    here = os.path.dirname(os.path.abspath(__file__))
    dirs = [getattr(sys, "_MEIPASS", None), os.path.dirname(sys.executable), here]
    for d in dirs:
        if d and os.path.isfile(os.path.join(d, name)):
            return os.path.join(d, name)
    return shutil.which("ffmpeg")


FFMPEG = find_ffmpeg()
HW = {"hevc": None, "h264": None}
HW_READY = threading.Event()
HAS_DDAGRAB = False
PROCS = set()  # запущенные ffmpeg, чтобы не оставлять их после закрытия программы
PROCS_LOCK = threading.Lock()


def kill_all():
    with PROCS_LOCK:
        procs = list(PROCS)
    for p in procs:
        try:
            p.kill()
        except Exception:
            pass


atexit.register(kill_all)


def open_loopback():
    """Звук Windows (всё, что играет на компьютере): WASAPI loopback через pyaudiowpatch.
    Возвращает (частота, каналы, очередь кусочков звука, функция закрытия)."""
    if not IS_WIN:
        raise RuntimeError("звук поддерживается только в Windows")
    import pyaudiowpatch as pa
    p = pa.PyAudio()
    try:
        wasapi = p.get_host_api_info_by_type(pa.paWASAPI)
        dev = p.get_device_info_by_index(wasapi["defaultOutputDevice"])
        if not dev.get("isLoopbackDevice"):
            for lb in p.get_loopback_device_info_generator():
                if dev["name"] in lb["name"]:
                    dev = lb
                    break
            else:
                raise RuntimeError("для динамиков нет устройства захвата")
        rate, ch = int(dev["defaultSampleRate"]), int(dev["maxInputChannels"])
        q = queue.Queue()

        def callback(data, frames, tinfo, status):
            q.put(data)
            return (None, pa.paContinue)

        stream = p.open(format=pa.paInt16, channels=ch, rate=rate, frames_per_buffer=rate // 100,
                        input=True, input_device_index=dev["index"], stream_callback=callback)
    except Exception:
        p.terminate()
        raise

    def close():
        try:
            stream.stop_stream()
            stream.close()
        finally:
            p.terminate()
    return rate, ch, q, close


AUDIO_OPENER = open_loopback  # в тестах подменяется


class AudioFeeder(threading.Thread):
    """Подаёт звук в ffmpeg строго «по часам»: в тишине WASAPI вообще не присылает данные,
    поэтому недостающее добиваем нулями, а лишнее и устаревшее выбрасываем.
    Так звук не уезжает относительно картинки и не копит задержку."""

    def __init__(self, pipe, q, rate, channels):
        super().__init__(daemon=True)
        self.pipe, self.q, self.rate, self.bpf = pipe, q, rate, 2 * channels
        self.halt = threading.Event()

    def run(self):
        t0, written, rate = time.monotonic(), 0, self.rate
        try:
            while not self.halt.is_set():
                try:
                    chunk = self.q.get(timeout=0.01)
                except queue.Empty:
                    chunk = None
                while self.q.qsize() > 12:  # накопилось больше ~120 мс — это устаревшее, выбрасываем
                    try:
                        self.q.get_nowait()
                    except queue.Empty:
                        break
                now = int((time.monotonic() - t0) * rate)
                if chunk:
                    frames = len(chunk) // self.bpf
                    pad = now - (written + frames)  # кусочек должен заканчиваться «сейчас»
                    if pad < -int(rate * 0.15):     # звук убегает вперёд (часы устройства) — выбрасываем
                        continue
                    if pad > int(rate * 0.03):
                        self.pipe.write(bytes(pad * self.bpf))
                        written += pad
                    self.pipe.write(chunk)
                    written += frames
                    self.pipe.flush()
                elif now - written > int(rate * 0.03):  # данных нет (тишина) — добиваем нулями
                    pad = min(now - written, rate // 2)
                    self.pipe.write(bytes(pad * self.bpf))
                    written += pad
                    self.pipe.flush()
        except (BrokenPipeError, OSError, ValueError):
            pass

    def stop(self):
        self.halt.set()


def run_ff(args, timeout=10):
    # stdin=DEVNULL нужен: в exe без консоли у процесса нет входного потока, и запуск падает
    return subprocess.run([FFMPEG, "-hide_banner", "-loglevel", "error"] + args,
                          stdin=subprocess.DEVNULL, capture_output=True, text=True,
                          timeout=timeout, creationflags=NO_WINDOW)


def detect_hw():
    """Находит видеокарту, умеющую кодировать видео (проверяет по-настоящему)."""
    global HAS_DDAGRAB
    try:
        if not FFMPEG:
            return
        enc_text = run_ff(["-encoders"]).stdout
        if IS_WIN:
            HAS_DDAGRAB = "ddagrab" in run_ff(["-filters"]).stdout
        for codec, names in (("hevc", ["hevc_nvenc", "hevc_amf", "hevc_qsv"]),
                             ("h264", ["h264_nvenc", "h264_amf", "h264_qsv"])):
            for n in names:
                if n not in enc_text:
                    continue
                try:
                    r = run_ff(["-f", "lavfi", "-i", "color=c=black:s=1280x720:r=30",
                                "-frames:v", "3", "-pix_fmt", "nv12", "-c:v", n,
                                "-f", "null", "-"], timeout=15)
                    if r.returncode == 0:
                        HW[codec] = n
                        break
                except Exception:
                    pass
    finally:
        HW_READY.set()


def parse_caps(q, fmt="ts"):
    """Что умеет декодировать зритель.
    ТВ-приложение: ?h264=3840x2160@30&hevc=3840x2160@60 (+ cap=1080p60, если нужно снизить).
    Браузер (fmt=mp4): только H.264, по умолчанию до 1080p60; больше: ?caps=3840x2160@60"""
    if fmt == "mp4":
        m = re.match(r"(\d+)x(\d+)@(\d+)", q.get("caps", [""])[0])
        return {"hevc": None, "h264": tuple(int(x) for x in m.groups()) if m else (1920, 1080, 60)}
    m = re.match(r"(\d+)p(\d+)", q.get("cap", [""])[0])
    if m:  # ТВ просит снизить качество (картинка не пошла): только H.264, ниже указанного
        h, f = int(m.group(1)), int(m.group(2))
        return {"hevc": None, "h264": (h * 16 // 9, h, f)}
    caps = {}
    for key in ("h264", "hevc"):
        m = re.match(r"(\d+)x(\d+)@(\d+)", q.get(key, [""])[0])
        caps[key] = tuple(int(x) for x in m.groups()) if m else None
    if not caps["h264"] and not caps["hevc"]:
        caps["h264"] = (1920, 1080, 30)
    return caps


def fits(tv, w, h, f):
    return bool(tv) and tv[0] >= w and tv[1] >= h and tv[2] >= f


def negotiate(box, caps):
    """Выбирает кодек и качество: как можно ближе к выбранному, но чтобы тянули ТВ и ПК."""
    W, H, F = box
    options = []
    if HW["hevc"]:
        options.append(("hevc", HW["hevc"], None))
    if HW["h264"]:
        options.append(("h264", HW["h264"], None))
    options.append(("h264", "libx264", SOFTWARE_LIMIT))

    targets = [(W, H, F)] + [t for t in LADDER
                             if t[0] * t[1] <= W * H and t[2] <= F and t != (W, H, F)]
    for t in targets:
        for codec, enc, limit in options:
            if limit and (t[0] > limit[0] or t[1] > limit[1] or t[2] > limit[2]):
                continue
            if fits(caps.get(codec), *t):
                note = ""
                if t != (W, H, F):
                    why = ("ТВ поддерживает меньше" if (HW["hevc"] or HW["h264"])
                           else "нет кодирования на видеокарте")
                    note = f"Снижено до {label(*t)}: {why}"
                return codec, enc, t, note
    return "h264", "libx264", (1280, 720, 30), "Снижено до 720p · 30 к/с: ТВ не подошёл формат"


def fit(sw, sh, bw, bh):
    """Вписывает экран в коробку без увеличения; размеры чётные."""
    k = min(bw / sw, bh / sh, 1.0)
    return max(2, int(sw * k) // 2 * 2), max(2, int(sh * k) // 2 * 2)


def bitrate_kb(codec, w, h, f):
    mbit = max(6.0, w * h * f * 0.10 / 1e6)
    if codec == "hevc":
        mbit *= 0.6
    return int(mbit * 1000)


def encoder_args(enc, kb, fps=60):
    # буфер кодировщика ~4 кадра: ключевой кадр не раздувается и не создаёт скачок задержки
    b, buf = f"{kb}k", f"{max(200, kb // max(1, fps) * 4)}k"
    if enc.endswith("_nvenc"):
        return ["-c:v", enc, "-preset", "p3", "-tune", "ll", "-rc", "cbr", "-b:v", b,
                "-maxrate", b, "-bufsize", buf, "-bf", "0", "-zerolatency", "1", "-delay", "0"]
    if enc.endswith("_amf"):
        return ["-c:v", enc, "-usage", "ultralowlatency", "-quality", "balanced", "-rc", "cbr",
                "-b:v", b, "-bf", "0"]
    if enc.endswith("_qsv"):
        return ["-c:v", enc, "-preset", "veryfast", "-b:v", b, "-maxrate", b, "-bf", "0", "-async_depth", "1"]
    return ["-c:v", "libx264", "-preset", "ultrafast", "-tune", "zerolatency",
            "-b:v", b, "-maxrate", b, "-bufsize", buf]


def build_cmd(mode, enc, kb, geo, mon_idx, out_w, out_h, fps, fmt="ts", audio=None):
    """mode: zerocopy (всё на видеокарте, без копий), ddagrab, gdigrab (Windows) или x11 (Linux)."""
    sw, sh = geo["width"], geo["height"]
    vf = []
    if mode in ("zerocopy", "ddagrab"):
        src = ["-f", "lavfi", "-i",
               f"ddagrab=output_idx={mon_idx - 1}:framerate={fps}:draw_mouse=1"]
        if mode == "ddagrab":
            vf += ["hwdownload", "format=bgra"]
    elif mode == "gdigrab":
        src = ["-f", "gdigrab", "-framerate", str(fps), "-draw_mouse", "1",
               "-offset_x", str(geo["left"]), "-offset_y", str(geo["top"]),
               "-video_size", f"{sw}x{sh}", "-i", "desktop"]
    else:
        disp = os.environ.get("DISPLAY", ":0")
        src = ["-f", "x11grab", "-framerate", str(fps), "-video_size", f"{sw}x{sh}",
               "-i", f"{disp}+{geo['left']},{geo['top']}"]
    if mode != "zerocopy":
        if (out_w, out_h) != (sw, sh):
            vf.append(f"scale={out_w}:{out_h}:flags=fast_bilinear")
        vf.append("format=yuv420p" if enc == "libx264" else "format=nv12")
    cmd = [FFMPEG, "-hide_banner", "-loglevel", "error", "-nostdin"] + src
    if audio:  # звук приходит в stdin: сырые отсчёты 16 бит
        cmd += ["-f", "s16le", "-ar", str(audio[0]), "-ac", str(audio[1]), "-i", "pipe:0",
                "-map", "0:v:0", "-map", "1:a:0"]
    if vf:
        cmd += ["-vf", ",".join(vf)]
    cmd += encoder_args(enc, kb, fps)
    cmd += ["-flags", "+low_delay"]
    if audio:
        cmd += ["-c:a", "aac", "-b:a", "192k", "-ar", "48000", "-ac", "2"]
    else:
        cmd += ["-an"]
    # passthrough: не дублировать и не «догонять» кадры, иначе после затора задержка копится
    # Ключевые кадры самые тяжёлые, поэтому для ТВ они идут раз в 5 секунд. Браузеру нужны чаще (раз в 2 секунды):
    # он стирает старый буфер, а стереть можно только до ключевого кадра. Новый зритель получает свой сразу.
    cmd += ["-g", str(fps * (2 if fmt == "mp4" else 5)), "-fps_mode", "passthrough"]
    if fmt == "mp4":  # короткие фрагменты (~33 мс) для плеера в браузере
        cmd += ["-f", "mp4", "-movflags", "frag_keyframe+empty_moov+default_base_moof",
                "-frag_duration", "33000", "-flush_packets", "1", "pipe:1"]
    else:
        cmd += ["-f", "mpegts", "-muxdelay", "0", "-muxpreload", "0", "-flush_packets", "1", "pipe:1"]
    return cmd


WORKING_MODE = {}


def capture_modes(enc, geo, out_w, out_h):
    """Способы захвата по порядку: от самого быстрого к самому надёжному."""
    if not IS_WIN:
        return ["x11"]
    modes = []
    zero = ((enc.endswith("_nvenc") or enc.endswith("_amf"))
            and (out_w, out_h) == (geo["width"], geo["height"])
            and out_w % 2 == 0 and out_h % 2 == 0)
    if HAS_DDAGRAB:
        if zero:
            modes.append("zerocopy")
        modes.append("ddagrab")
    modes.append("gdigrab")
    pref = WORKING_MODE.get(enc)  # то, что уже сработало, пробуем первым
    if pref in modes:
        modes.remove(pref)
        modes.insert(0, pref)
    return modes
# ---------------------------------------------------------------- JPEG-поток (запасной, для браузера)
PAGE = r'''<!doctype html>
<html><head><meta charset="utf-8"><title>ScreenCast</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
html,body{margin:0;height:100%;background:#000;overflow:hidden;cursor:none}
video,img{position:absolute;left:0;top:0;width:100%;height:100%;object-fit:contain;background:#000}
#msg{position:absolute;left:0;right:0;bottom:14px;text-align:center;color:#c9a8ff;font:18px sans-serif}
</style></head><body>
<video id="v" autoplay muted playsinline></video>
<img id="f" alt="" style="display:none">
<div id="msg"></div>
<script>
(function () {
  var v = document.getElementById('v'), img = document.getElementById('f'), msg = document.getElementById('msg');
  var qs = location.search, params = new URLSearchParams(qs);
  function say(t) { msg.textContent = t || ''; }
  function fails() { return parseInt(window.name, 10) || 0; }

  // Запасной режим: поток картинок (если браузер не умеет видео)
  function fallback() {
    v.style.display = 'none'; img.style.display = 'block'; say('');
    img.onerror = function () { window.name = '0'; setTimeout(function () { location.reload(); }, 3000); };
    img.src = '/stream';
  }
  // Не вышло — пробуем ещё, после трёх неудач переходим на картинки
  function retry(why) {
    var n = fails() + 1; window.name = String(n);
    if (n >= 3) { fallback(); return; }
    say((why || 'Нет сигнала') + '… повтор ' + n);
    setTimeout(function () { location.reload(); }, 1200);
  }
  function concat(list) {
    var n = 0, i; for (i = 0; i < list.length; i++) n += list[i].length;
    var out = new Uint8Array(n), o = 0;
    for (i = 0; i < list.length; i++) { out.set(list[i], o); o += list[i].length; }
    return out;
  }
  function hasText(arr, s) {
    for (var i = 0; i < arr.length - s.length; i++) {
      var ok = true;
      for (var j = 0; j < s.length; j++) { if (arr[i + j] !== s.charCodeAt(j)) { ok = false; break; } }
      if (ok) return true;
    }
    return false;
  }
  // Строка кодека avc1.PPCCLL из блока avcC служебной части
  function codecFrom(init) {
    for (var i = 0; i < init.length - 8; i++) {
      if (init[i] === 0x61 && init[i + 1] === 0x76 && init[i + 2] === 0x63 && init[i + 3] === 0x43) {
        var h = function (b) { return ('0' + b.toString(16)).slice(-2); };
        return 'avc1.' + h(init[i + 5]) + h(init[i + 6]) + h(init[i + 7]);
      }
    }
    return null;
  }

  async function start() {
    if (!window.MediaSource || !window.ReadableStream || !window.fetch) { fallback(); return; }
    say('Подключаюсь…');
    var ctl = new AbortController(), resp;
    try { resp = await fetch('/live.mp4' + qs, { signal: ctl.signal, cache: 'no-store' }); }
    catch (e) { retry('Нет связи с компьютером'); return; }
    if (!resp.ok || !resp.body) { fallback(); return; }
    var reader = resp.body.getReader();
    var buf = new Uint8Array(0);
    function feed(chunk) { buf = concat([buf, chunk]); }
    function nextBox() {
      if (buf.length < 8) return null;
      var size = ((buf[0] << 24) | (buf[1] << 16) | (buf[2] << 8) | buf[3]) >>> 0;
      if (size < 8 || buf.length < size) return null;
      var type = String.fromCharCode(buf[4], buf[5], buf[6], buf[7]);
      var data = buf.slice(0, size); buf = buf.subarray(size);
      return { type: type, data: data };
    }
    var watchdog = setTimeout(function () {
      if (v.readyState < 2) { try { ctl.abort(); } catch (e) {} retry('Нет картинки'); }
    }, 9000);

    // 1. служебная часть: ftyp + moov
    var initParts = [];
    for (;;) {
      var b = nextBox();
      if (!b) {
        var r = await reader.read();
        if (r.done) { retry('Поток оборвался'); return; }
        feed(r.value); continue;
      }
      initParts.push(b.data);
      if (b.type === 'moov') break;
    }
    var init = concat(initParts);
    var hasAudio = hasText(init, 'mp4a');
    var mime = params.get('mime') || ('video/mp4; codecs="' + (codecFrom(init) || 'avc1.640028') + (hasAudio ? ', mp4a.40.2' : '') + '"');
    if (!MediaSource.isTypeSupported(mime)) { fallback(); return; }

    // 2. плеер
    var ms = new MediaSource(); v.src = URL.createObjectURL(ms);
    await new Promise(function (res) { ms.addEventListener('sourceopen', res, { once: true }); });
    var sb = ms.addSourceBuffer(mime), queue = [init];
    function pump() {
      if (sb.updating || !queue.length) return;
      try { sb.appendBuffer(queue.shift()); }
      catch (e) { if (e.name !== 'QuotaExceededError') { retry('Ошибка плеера'); } }
    }
    sb.addEventListener('updateend', pump);
    v.addEventListener('playing', function () {
      window.name = '0'; clearTimeout(watchdog); say('');
      if (hasAudio && v.muted && !params.get('mute')) {
        // пробуем включить звук; если браузер не разрешает без нажатия — ждём нажатия на пульте
        v.muted = false;
        setTimeout(function () {
          if (v.paused) { v.muted = true; var p = v.play(); if (p && p.catch) p.catch(function () {}); say('Нажмите OK, чтобы включить звук'); }
        }, 500);
      }
    });
    ['click', 'keydown', 'touchstart'].forEach(function (ev) {
      document.addEventListener(ev, function () { if (v.muted) { v.muted = false; say(''); } if (v.paused) { v.play(); } });
    });
    pump();

    // держим картинку «вживую»: не копим задержку, старое выбрасываем
    setInterval(function () {
      if (!v.buffered.length) return;
      var end = v.buffered.end(v.buffered.length - 1), lag = end - v.currentTime;
      if (v.paused) { var p = v.play(); if (p && p.catch) p.catch(function () {}); }
      if (lag > 0.6) { v.currentTime = end - 0.12; v.playbackRate = 1; }
      else if (lag > 0.25) { v.playbackRate = 1.05; }
      else { v.playbackRate = 1; }
      var start = v.buffered.start(0);
      if (!sb.updating && v.currentTime - start > 4) { try { sb.remove(start, v.currentTime - 1); } catch (e) {} }
    }, 100);

    // 3. сами кадры: пары moof + mdat
    var moof = null;
    for (;;) {
      var bx = nextBox();
      if (!bx) {
        var rd = await reader.read();
        if (rd.done) break;
        feed(rd.value); continue;
      }
      if (bx.type === 'moof') { moof = bx.data; }
      else if (bx.type === 'mdat' && moof) { queue.push(concat([moof, bx.data])); moof = null; pump(); }
    }
    retry('Трансляция остановлена');
  }
  start();
})();
</script></body></html>'''.encode("utf-8")


def capture_loop(gen):
    """Снимает экран и кладёт JPEG-кадры в общее состояние (только для браузера)."""
    with mss.mss() as sct:
        while state.running and state.gen == gen:
            start = time.time()
            if state.viewers == 0:  # никто не смотрит — не тратим процессор
                time.sleep(0.2)
                continue
            try:
                idx = min(state.monitor, len(sct.monitors) - 1)
                shot = sct.grab(sct.monitors[idx])
                img = Image.frombytes("RGB", shot.size, shot.bgra, "raw", "BGRX")
                if img.width > state.width:
                    h = int(img.height * state.width / img.width)
                    img = img.resize((state.width, h), Image.BILINEAR)
                buf = io.BytesIO()
                img.save(buf, "JPEG", quality=int(state.quality))
                state.publish(buf.getvalue())
            except Exception:
                time.sleep(0.3)
            delay = 1.0 / max(1, state.fps) - (time.time() - start)
            if delay > 0:
                time.sleep(delay)


DISCOVERY_PORT = 50505


def beacon_loop(ip, port, gen):
    """Каждую секунду рассылает по сети «я здесь», чтобы ТВ нашёл компьютер сам."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    try:
        sock.bind((ip, 0))  # слать именно через Wi-Fi/Ethernet, а не через VPN и виртуальные адаптеры
    except OSError:
        pass
    msg = f"SCREENCAST|{ip}|{port}".encode()
    targets = ["255.255.255.255", ip.rsplit(".", 1)[0] + ".255"]
    while state.running and state.gen == gen:
        for t in targets:
            try:
                sock.sendto(msg, (t, DISCOVERY_PORT))
            except OSError:
                pass
        time.sleep(1)
    sock.close()


def tail_log():
    """Последняя строка с ошибкой из лога ffmpeg — чтобы показать причину в окне."""
    try:
        with open(os.path.join(tempfile.gettempdir(), "screencast_ffmpeg.log"), "rb") as fh:
            fh.seek(0, os.SEEK_END)
            fh.seek(max(0, fh.tell() - 1500))
            lines = fh.read().decode("utf-8", "replace").splitlines()
    except OSError:
        return "нет лога"
    for line in reversed(lines):
        line = line.strip()
        if line and not line.startswith("---") and "-hide_banner" not in line:
            return line[:110]
    return "ffmpeg ничего не сообщил"


def spawn(cmd, mode, stdin=subprocess.DEVNULL):
    """Запускает ffmpeg; лог пишет в %TEMP%\\screencast_ffmpeg.log."""
    try:
        log = open(os.path.join(tempfile.gettempdir(), "screencast_ffmpeg.log"), "ab")
        log.write(f"\n--- {time.strftime('%H:%M:%S')} режим {mode}\n{' '.join(cmd)}\n".encode())
        log.flush()
    except OSError:
        log = None
    try:
        proc = subprocess.Popen(cmd, stdin=stdin, stdout=subprocess.PIPE,
                                stderr=log or subprocess.DEVNULL, creationflags=NO_WINDOW)
    finally:
        if log:
            log.close()
    with PROCS_LOCK:
        PROCS.add(proc)
    return proc


def reap(proc):
    try:
        if proc.stdin:
            proc.stdin.close()
    except Exception:
        pass
    try:
        proc.kill()
        proc.wait(timeout=3)
    except Exception:
        pass
    try:
        proc.stdout.close()
    except Exception:
        pass
    with PROCS_LOCK:
        PROCS.discard(proc)


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        u = urllib.parse.urlparse(self.path)
        if u.path == "/live.ts":
            self.live(urllib.parse.parse_qs(u.query), "ts")
        elif u.path == "/live.mp4":
            self.live(urllib.parse.parse_qs(u.query), "mp4")
        elif u.path == "/ping":  # так ТВ-приложение находит компьютер без UDP
            body = b"SCREENCAST"
            self.send_response(200)
            self.send_header("Content-Type", "text/plain")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        elif u.path.startswith("/stream"):
            self.stream()
        else:
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(PAGE)))
            self.end_headers()
            self.wfile.write(PAGE)

    # --- видео для ТВ-приложения
    def live(self, q, fmt="ts"):
        if not FFMPEG:
            self.send_error(404, "ffmpeg not found")
            return
        try:
            # мелкие буферы: при заторе в Wi-Fi задержка не копится
            self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            self.connection.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 256 * 1024)
        except OSError:
            pass
        # заголовки сразу: пока запускается ffmpeg, плеер ТВ не считает соединение зависшим
        self.send_response(200)
        self.send_header("Content-Type", "video/mp2t" if fmt == "ts" else "video/mp4")
        self.send_header("Cache-Control", "no-cache, no-store")
        self.send_header("Connection", "close")
        self.end_headers()

        proc = feeder = closer = None
        counted = False
        try:
            HW_READY.wait(20)
            ver = state.preset_ver
            _, _, bw, bh, bf = PRESETS[state.preset]
            codec, enc, t, note = negotiate((bw, bh, bf), parse_caps(q, fmt))
            with mss.mss() as sct:
                idx = min(state.monitor, len(sct.monitors) - 1)
                geo = sct.monitors[idx]
            out_w, out_h = fit(geo["width"], geo["height"], t[0], t[1])
            fps = t[2]
            kb = bitrate_kb(codec, out_w, out_h, fps)

            # звук компьютера (если не получится — идём дальше без него и говорим почему)
            audio = aq = None
            state.audio_error = ""
            if state.audio_on:
                try:
                    rate, ch, aq, closer = AUDIO_OPENER()
                    audio = (rate, ch)
                except Exception as e:
                    state.audio_error = f"Звук недоступен: {e}"

            data = b""
            for with_audio in ((True, False) if audio else (False,)):
                for mode in capture_modes(enc, geo, out_w, out_h):
                    a = audio if with_audio else None
                    try:
                        proc = spawn(build_cmd(mode, enc, kb, geo, idx, out_w, out_h, fps, fmt, a), mode,
                                     subprocess.PIPE if a else subprocess.DEVNULL)
                    except OSError as e:  # ffmpeg не запускается (удалён, заблокирован антивирусом)
                        state.last_error = f"ffmpeg не запускается: {e}"
                        return
                    if a:
                        while not aq.empty():  # старый звук не нужен
                            aq.get_nowait()
                        feeder = AudioFeeder(proc.stdin, aq, rate, ch)
                        feeder.start()
                    data = os.read(proc.stdout.fileno(), 65536)
                    if data:
                        WORKING_MODE[enc] = mode
                        break
                    if feeder:
                        feeder.stop()
                        feeder = None
                    reap(proc)  # этот способ захвата не заработал — пробуем следующий
                    proc = None
                if proc:
                    if audio and not with_audio:
                        state.audio_error = "Звук отключён: ffmpeg не принял звук"
                    break
            if not proc:
                state.last_error = "Захват экрана не запустился: " + tail_log()
                return
            state.last_error = ""

            state.tv_viewers += 1
            counted = True
            state.live_info = (f"{out_w}×{out_h} · {fps} к/с · "
                               f"{'H.265' if codec == 'hevc' else 'H.264'}"
                               f"{' · звук' if feeder else ''}")
            state.note = " · ".join(x for x in (note, state.audio_error) if x)
            self.wfile.write(data)
            fd = proc.stdout.fileno()
            while state.running and state.preset_ver == ver:
                data = os.read(fd, 65536)
                if not data:
                    break
                self.wfile.write(data)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass
        except Exception as e:
            state.last_error = f"Ошибка трансляции: {e}"
        finally:
            if feeder:
                feeder.stop()
            if proc:
                reap(proc)
            if closer:
                try:
                    closer()
                except Exception:
                    pass
            if counted:
                state.tv_viewers -= 1
                if state.tv_viewers <= 0:
                    state.live_info = ""

    # --- запасной поток для браузера
    def stream(self):
        self.send_response(200)
        self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=frame")
        self.send_header("Cache-Control", "no-cache, no-store")
        self.send_header("Connection", "close")
        self.end_headers()
        state.viewers += 1
        last = 0
        try:
            while state.running:
                frame, last_new = state.wait_frame(last)
                if frame is None or last_new == last:
                    continue
                last = last_new
                self.wfile.write(
                    b"--frame\r\nContent-Type: image/jpeg\r\nContent-Length: %d\r\n\r\n"
                    % len(frame)
                )
                self.wfile.write(frame)
                self.wfile.write(b"\r\n")
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass
        finally:
            state.viewers -= 1


def local_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("8.8.8.8", 80))
        return s.getsockname()[0]
    except OSError:
        pass  # нет выхода в интернет (роутер без WAN): ищем адрес иначе
    finally:
        s.close()
    try:
        for ip in socket.gethostbyname_ex(socket.gethostname())[2]:
            if not ip.startswith("127."):
                return ip
    except OSError:
        pass
    return "127.0.0.1"


# ---------------------------------------------------------------- окно
def mix(c1, c2, t):
    """Смешивает два цвета #rrggbb: t=0 даёт c1, t=1 даёт c2."""
    a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))


BG = "#0d0716"
CARD = "#1a1030"
CARD_HI = "#251645"
ACCENT = "#b66dff"
ACCENT_DEEP = "#7b3fe4"
PINK = "#ff5fa2"
TEXT = "#f3eaff"
MUTED = "#8f7fb0"
OK = "#5cf2b0"
WARN = "#ffb86b"


class App:
    PORT = 8080
    W, H = 520, 700
    CX, CY, R = 260, 252, 62  # круглая кнопка

    def __init__(self, root):
        self.root = root
        self.server = None
        self.monitor = 1
        self.hover = None
        self.copied_until = 0.0
        self.phase = 0.0
        self.url = ""
        self.err = ""
        self.hits = []
        self._btn_key = None

        with mss.mss() as sct:
            self.n_monitors = max(1, len(sct.monitors) - 1)

        try:  # масштаб Windows (125%, 150%...): окно рисуем в базовых координатах и растягиваем
            self.S = max(1.0, min(3.0, float(os.environ.get("SC_SCALE") or root.winfo_fpixels("1i") / 96)))
        except Exception:
            self.S = 1.0
        root.tk.call("tk", "scaling", self.S * 96 / 72)
        root.title("ScreenCast")
        root.geometry(f"{int(self.W * self.S)}x{int(self.H * self.S)}")
        root.resizable(False, False)
        root.configure(bg=BG)
        self.dark_titlebar()

        c = self.c = tk.Canvas(root, width=int(self.W * self.S), height=int(self.H * self.S), bg=BG,
                               highlightthickness=0, bd=0)
        c.pack()
        c.bind("<Button-1>", self.on_click)
        c.bind("<Motion>", self.on_motion)

        threading.Thread(target=detect_hw, daemon=True).start()
        self.draw_static()
        self.draw_dynamic()
        root.protocol("WM_DELETE_WINDOW", self.close)
        self.apply_settings()
        self.animate()
        self.tick()

    # ---------- рисование ----------
    def dark_titlebar(self):
        """Тёмная рамка окна в Windows 10/11 (если доступно)."""
        try:
            import ctypes
            self.root.update()
            hwnd = ctypes.windll.user32.GetParent(self.root.winfo_id())
            ctypes.windll.dwmapi.DwmSetWindowAttribute(
                hwnd, 20, ctypes.byref(ctypes.c_int(1)), 4)
        except Exception:
            pass

    def rrect(self, x1, y1, x2, y2, r, **kw):
        pts = [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y2 - r, x2, y2,
               x2 - r, y2, x1 + r, y2, x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]
        return self.c.create_polygon(pts, smooth=True, **kw)

    def draw_static(self):
        c = self.c
        for y in range(190):
            c.create_line(0, y, self.W, y, fill=mix("#4b1490", BG, (y / 190) ** 0.8), width=self.S + 1)
        for x, y, s, col in [(60, 40, 14, ACCENT), (450, 62, 18, PINK), (108, 128, 10, PINK),
                             (410, 138, 12, ACCENT), (30, 98, 9, ACCENT), (488, 112, 9, PINK)]:
            c.create_text(x, y, text="✦", fill=mix(BG, col, 0.55), font=("Segoe UI Symbol", s))
        c.create_text(self.W // 2, 52, text="ScreenCast", fill=TEXT,
                      font=("Segoe UI", 30, "bold"))
        c.create_text(self.W // 2, 90, text="экран компьютера  →  телевизор",
                      fill=mix(TEXT, ACCENT, 0.45), font=("Segoe UI", 12))
        c.create_text(self.W // 2, self.H - 22,
                      text="ПК и телевизор должны быть в одной Wi-Fi сети",
                      fill=MUTED, font=("Segoe UI", 10))
        c.addtag_withtag("static", "all")
        c.scale("static", 0, 0, self.S, self.S)

    def idle_note(self):
        if state.last_error:
            return state.last_error, WARN
        if not HW_READY.is_set():
            return "Проверяю видеокарту…", MUTED
        if not FFMPEG:
            return "ffmpeg не найден: видео для ТВ-приложения недоступно", WARN
        if HW["hevc"]:
            return f"Кодирование на видеокарте · H.265 ({HW['hevc']})", MUTED
        if HW["h264"]:
            return f"Кодирование на видеокарте · H.264 ({HW['h264']})", MUTED
        return "Видеокарта не умеет кодировать видео: максимум 1080p", WARN

    def draw_dynamic(self):
        """Всё, что меняется при кликах: статус, карточка адреса, пресеты, мониторы."""
        c = self.c
        c.delete("dyn")
        self.hits = []
        live = state.running
        W = self.W

        if not live:
            txt, col = (self.err, WARN) if self.err else ("Готов к запуску", MUTED)
        elif state.tv_viewers and state.live_info:
            txt, col = f"●  {state.live_info}", OK
        elif state.viewers:
            txt, col = f"●  В эфире (браузер) · зрителей: {state.viewers}", OK
        else:
            txt, col = "Ждём подключения телевизора…", ACCENT
        c.create_text(W // 2, 378, text=txt, fill=col, font=("Segoe UI", 14, "bold"), tags="dyn")

        self.rrect(28, 400, W - 28, 490, 18, fill=CARD, outline=CARD_HI, width=1, tags="dyn")
        c.create_text(W // 2, 421, text="Адрес для браузера телевизора",
                      fill=MUTED, font=("Segoe UI", 10), tags="dyn")
        if live:
            c.create_text(W // 2, 452, text=self.url, fill=TEXT,
                          font=("Consolas", 22, "bold"), tags="dyn")
            copied = time.time() < self.copied_until
            c.create_text(W // 2, 477,
                          text="Скопировано ✓" if copied else "нажмите, чтобы скопировать",
                          fill=OK if copied else mix(MUTED, ACCENT, 0.4),
                          font=("Segoe UI", 9), tags="dyn")
            self.hits.append((28, 400, W - 28, 490, self.copy))
        else:
            c.create_text(W // 2, 455, text="—  —  —", fill=mix(BG, MUTED, 0.6),
                          font=("Consolas", 22, "bold"), tags="dyn")

        c.create_text(36, 522, text="КАЧЕСТВО", anchor="w", fill=MUTED,
                      font=("Segoe UI", 9, "bold"), tags="dyn")
        cw, gap = 110, 8
        x0 = (W - (4 * cw + 3 * gap)) // 2
        for i, (name, sub, *_rest) in enumerate(PRESETS):
            x = x0 + i * (cw + gap)
            sel = i == state.preset
            hov = self.hover == ("preset", i)
            fill = ACCENT_DEEP if sel else (CARD_HI if hov else CARD)
            self.rrect(x, 538, x + cw, 592, 14, fill=fill,
                       outline=ACCENT if sel else CARD_HI, width=2 if sel else 1, tags="dyn")
            c.create_text(x + cw // 2, 556, text=name, fill=TEXT if sel else mix(TEXT, MUTED, 0.3),
                          font=("Segoe UI", 11, "bold"), tags="dyn")
            c.create_text(x + cw // 2, 577, text=sub,
                          fill=mix(TEXT, ACCENT_DEEP, 0.25) if sel else MUTED,
                          font=("Segoe UI", 9), tags="dyn")
            self.hits.append((x, 538, x + cw, 592, lambda i=i: self.set_preset(i)))

        if self.n_monitors > 1:
            c.create_text(36, 618, text="МОНИТОР", anchor="w", fill=MUTED,
                          font=("Segoe UI", 9, "bold"), tags="dyn")
            mw = 54
            for m in range(1, self.n_monitors + 1):
                x = 120 + (m - 1) * (mw + 8)
                sel = m == self.monitor
                hov = self.hover == ("mon", m)
                self.rrect(x, 604, x + mw, 634, 12,
                           fill=ACCENT_DEEP if sel else (CARD_HI if hov else CARD),
                           outline=ACCENT if sel else CARD_HI, width=2 if sel else 1, tags="dyn")
                c.create_text(x + mw // 2, 619, text=str(m), fill=TEXT,
                              font=("Segoe UI", 11, "bold"), tags="dyn")
                self.hits.append((x, 604, x + mw, 634, lambda m=m: self.set_monitor(m)))

        # звук: вкл/выкл
        sel = state.audio_on
        hov = self.hover == ("snd",)
        self.rrect(380, 604, 492, 634, 12, fill=ACCENT_DEEP if sel else (CARD_HI if hov else CARD),
                   outline=ACCENT if sel else CARD_HI, width=2 if sel else 1, tags="dyn")
        c.create_text(436, 619, text="Звук: вкл" if sel else "Звук: выкл", fill=TEXT,
                      font=("Segoe UI", 10, "bold"), tags="dyn")
        self.hits.append((380, 604, 492, 634, self.toggle_audio))

        # пояснение: что реально получилось / чем кодируем
        if state.note and state.tv_viewers:
            ntxt, ncol = state.note, WARN
        else:
            ntxt, ncol = self.idle_note()
        c.create_text(W // 2, 656, text=ntxt, fill=ncol, width=(self.W - 60) * self.S,
                      font=("Segoe UI", 9), tags="dyn")
        c.scale("dyn", 0, 0, self.S, self.S)

    def draw_button(self):
        c = self.c
        c.delete("btn")
        cx, cy, R = self.CX, self.CY, self.R
        live = state.running
        pulse = (math.sin(self.phase) + 1) / 2 if live else 0
        hov = self.hover == ("power",)
        base = PINK if live else ACCENT

        for i in range(5):
            r = R + 10 + i * 7 + (pulse * 5 if live else 0)
            k = (0.36 - i * 0.07) * (1.15 if hov else 1.0)
            c.create_oval(cx - r, cy - r, cx + r, cy + r,
                          outline=mix(BG, base, k), width=2, tags="btn")
        fill = mix(CARD_HI, ACCENT_DEEP, 0.55 + 0.3 * pulse) if live else (CARD_HI if hov else CARD)
        c.create_oval(cx - R, cy - R, cx + R, cy + R, fill=fill, outline=base, width=4, tags="btn")
        c.create_arc(cx - R + 9, cy - R + 9, cx + R - 9, cy + R - 9, start=105, extent=55,
                     style="arc", outline=mix(fill, "#ffffff", 0.18), width=3, tags="btn")
        if live:
            s = 20
            self.rrect(cx - s, cy - s, cx + s, cy + s, 6, fill=TEXT, tags="btn")
        else:
            c.create_arc(cx - 24, cy - 22, cx + 24, cy + 26, start=130, extent=280,
                         style="arc", outline=TEXT, width=6, tags="btn")
            c.create_line(cx, cy - 32, cx, cy - 4, fill=TEXT, width=6,
                          capstyle="round", tags="btn")
        c.scale("btn", 0, 0, self.S, self.S)

    # ---------- события ----------
    def hit_at(self, x, y):
        if (x - self.CX) ** 2 + (y - self.CY) ** 2 <= (self.R + 6) ** 2:
            return ("power",), self.toggle
        for x1, y1, x2, y2, cb in self.hits:
            if x1 <= x <= x2 and y1 <= y <= y2:
                return ("area", x1, y1), cb
        return None, None

    def on_click(self, e):
        _, cb = self.hit_at(e.x / self.S, e.y / self.S)
        if cb:
            cb()

    def on_motion(self, e):
        ex, ey = e.x / self.S, e.y / self.S
        key, cb = self.hit_at(ex, ey)
        self.c.configure(cursor="hand2" if cb else "")
        new = None
        if key == ("power",):
            new = key
        else:
            cw, gap = 110, 8
            x0 = (self.W - (4 * cw + 3 * gap)) // 2
            for i in range(4):
                x = x0 + i * (cw + gap)
                if x <= ex <= x + cw and 538 <= ey <= 592:
                    new = ("preset", i)
            if self.n_monitors > 1:
                for m in range(1, self.n_monitors + 1):
                    x = 120 + (m - 1) * 62
                    if x <= ex <= x + 54 and 604 <= ey <= 634:
                        new = ("mon", m)
            if 380 <= ex <= 492 and 604 <= ey <= 634:
                new = ("snd",)
        if new != self.hover:
            self.hover = new
            self.draw_dynamic()

    # ---------- действия ----------
    def set_preset(self, i):
        state.preset = i
        state.preset_ver += 1  # ТВ-поток перезапустится с новым качеством
        self.apply_settings()
        self.draw_dynamic()

    def toggle_audio(self):
        state.audio_on = not state.audio_on
        state.preset_ver += 1  # поток перезапустится со звуком или без
        self.draw_dynamic()

    def set_monitor(self, m):
        self.monitor = m
        state.preset_ver += 1
        self.apply_settings()
        self.draw_dynamic()

    def apply_settings(self):
        _, _, w, _h, f = PRESETS[state.preset]
        # запасной JPEG-поток (для браузеров без поддержки видео): не выше Full HD
        state.width, state.quality, state.fps = min(w, 1920), 85, min(f, 30)
        state.monitor = self.monitor

    def toggle(self):
        self.stop() if state.running else self.start()

    def start(self):
        server = None
        for _ in range(12):  # после «стоп» порт освобождается не сразу — ждём до секунды
            try:
                server = ThreadingHTTPServer(("0.0.0.0", self.PORT), Handler)
                break
            except OSError:
                time.sleep(0.1)
        if not server:
            self.err = f"Порт {self.PORT} занят другой программой"
            self.draw_dynamic()
            return
        self.err = ""
        self.server = server
        self.server.daemon_threads = True
        state.gen += 1
        gen = state.gen
        state.running = True
        self.apply_settings()
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        threading.Thread(target=capture_loop, args=(gen,), daemon=True).start()
        ip = local_ip()
        threading.Thread(target=beacon_loop, args=(ip, self.PORT, gen), daemon=True).start()
        self.url = f"http://{ip}:{self.PORT}"
        self.draw_dynamic()

    def stop(self):
        state.running = False
        with state.cond:
            state.cond.notify_all()
        server, self.server = self.server, None
        if server:
            def down():
                try:
                    server.shutdown()
                except Exception:
                    pass
                server.server_close()
            threading.Thread(target=down, daemon=True).start()
        self.url = ""
        self.draw_dynamic()

    def copy(self):
        if state.running and self.url:
            self.root.clipboard_clear()
            self.root.clipboard_append(self.url)
            self.copied_until = time.time() + 1.6
            self.draw_dynamic()

    # ---------- циклы ----------
    def animate(self):
        live = state.running
        key = (live, self.hover == ("power",))
        if live or key != self._btn_key:  # в покое кнопка статична — не перерисовываем зря
            self.phase += 0.12
            self.draw_button()
            self._btn_key = key
        self.root.after(33 if live else 100, self.animate)

    def tick(self):
        self.draw_dynamic()
        self.root.after(700, self.tick)

    def close(self):
        self.stop()
        kill_all()
        self.root.destroy()


def enable_dpi():
    """Чтобы Windows не растягивала окно и мониторы показывали настоящее разрешение (важно для 4K)."""
    if not IS_WIN:
        return
    try:
        import ctypes
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(2)
        except Exception:
            ctypes.windll.user32.SetProcessDPIAware()
    except Exception:
        pass


if __name__ == "__main__":
    enable_dpi()
    root = tk.Tk()
    App(root)
    root.mainloop()
