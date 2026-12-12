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
from array import array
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
        self.volume = 100          # громкость 0..100 (0 — тишина), меняется на лету
        self.audio_device = None   # имя выбранного источника звука; None — динамики по умолчанию
        self.audio_peak = 0.0      # уровень звука 0..1 (для индикатора в окне)
        self.audio_live = False    # звук сейчас уходит в ffmpeg
        self.audio_error = ""
        self.last_ping = 0.0       # когда ТВ в последний раз стучался в /ping (автопоиск)
        self.last_ping_ip = ""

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
VERSION = "2026.12.12-1"
HW_READY = threading.Event()
PROBE_READY = threading.Event()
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


def _loopback_candidates(p, pa):
    """Устройства для записи звука: сначала динамики по умолчанию, затем все остальные."""
    if state.audio_device:  # источник выбран вручную — берём только его
        for lb in p.get_loopback_device_info_generator():
            if lb["name"] == state.audio_device:
                return [lb]
        raise RuntimeError(f"выбранный источник звука не найден: {state.audio_device}")
    out, seen = [], set()

    def add(d):
        if d and d["index"] not in seen:
            seen.add(d["index"])
            out.append(d)

    try:
        add(p.get_default_wasapi_loopback())
    except Exception:
        pass
    try:
        wasapi = p.get_host_api_info_by_type(pa.paWASAPI)
        dev = p.get_device_info_by_index(wasapi["defaultOutputDevice"])
        if dev.get("isLoopbackDevice"):
            add(dev)
        else:
            for lb in p.get_loopback_device_info_generator():
                if dev["name"] in lb["name"]:
                    add(lb)
    except Exception:
        pass
    try:
        for lb in p.get_loopback_device_info_generator():
            add(lb)
    except Exception:
        pass
    return out


AUDIO_CACHE = {"ok": None, "fail_until": 0.0, "fail_msg": ""}


def list_loopbacks():
    """Имена устройств, звук которых можно передавать (динамики, наушники, HDMI…)."""
    if not IS_WIN:
        return []
    try:
        import pyaudiowpatch as pa
        p = pa.PyAudio()
        try:
            names = [d["name"] for d in p.get_loopback_device_info_generator()]
        finally:
            p.terminate()
        return list(dict.fromkeys(names))
    except Exception:
        return []


AUDIO_LISTER = list_loopbacks  # в тестах подменяется


def short_dev(name, n=34):
    name = name.replace(" [Loopback]", "")
    return name if len(name) <= n else name[:n - 1] + "…"


def pcm16(data, fmt, pa):
    """Приводит кусочек звука любого формата к 16 битам (ffmpeg ждёт именно их)."""
    if fmt == pa.paInt16:
        return data
    if fmt == pa.paFloat32:
        f = array("f")
        f.frombytes(data[:len(data) // 4 * 4])
        return array("h", [max(-32768, min(32767, int(v * 32767))) for v in f]).tobytes()
    if fmt == pa.paInt32:  # старшие два байта каждого отсчёта
        n = len(data) // 4 * 4
        out = bytearray(n // 2)
        out[0::2], out[1::2] = data[2:n:4], data[3:n:4]
        return bytes(out)
    n = len(data) // 3 * 3  # paInt24
    out = bytearray(n // 3 * 2)
    out[0::2], out[1::2] = data[1:n:3], data[2:n:3]
    return bytes(out)


def open_portaudio():
    """Звук Windows (всё, что играет на компьютере): WASAPI loopback через pyaudiowpatch.
    Перебирает устройства и параметры, пока что-то не откроется (на разных звуковых картах
    подходят разные частоты и число каналов — «Unanticipated host error» как раз про это).
    Удачный вариант запоминается; если ничего не подошло, минуту не пробуем снова, чтобы
    не задерживать начало трансляции при каждом подключении телевизора.
    Возвращает (частота, каналы, очередь кусочков звука, функция закрытия)."""
    if not IS_WIN:
        raise RuntimeError("звук поддерживается только в Windows")
    import pyaudiowpatch as pa
    p = pa.PyAudio()
    errors = []
    deadline = time.time() + 5.0  # на весь перебор — не больше пяти секунд
    try:
        plan = []
        for dev in _loopback_candidates(p, pa):
            drate, dch = int(dev["defaultSampleRate"]), int(dev["maxInputChannels"])
            rates = [r for i, r in enumerate([drate, 48000, 44100]) if r not in [drate, 48000, 44100][:i]]
            chans = [c for i, c in enumerate([dch, 2, 1]) if c > 0 and c not in [dch, 2, 1][:i]]
            for rate in rates:
                for ch in chans:
                    for fpb in (512, 0, rate // 100, 1024):
                        for fmt in (pa.paInt16, pa.paFloat32, pa.paInt32, pa.paInt24):  # у части карт формат другой
                            plan.append((dev, rate, ch, fpb, fmt))

        def likely(it):  # сначала самые правдоподобные сочетания, редкие — в конец
            dev, rate, ch, fpb, fmt = it
            drate, dch = int(dev["defaultSampleRate"]), int(dev["maxInputChannels"])
            return (rate != drate or ch != dch, ch != 2, fpb not in (512, 0))
        plan.sort(key=likely)  # сортировка устойчивая: внутри группы порядок «512, авто, 10 мс…», int16 до float32
        if not plan:
            raise RuntimeError("не найдено устройство для записи звука")
        good = AUDIO_CACHE["ok"]
        if good:  # то, что получилось в прошлый раз, пробуем первым
            plan.sort(key=lambda it: (it[0]["index"], it[1], it[2], it[3], it[4]) != good)
        for dev, rate, ch, fpb, fmt in plan:
            if time.time() > deadline:
                errors.append("слишком долго подбираем параметры")
                break
            q = queue.Queue()

            def callback(data, frames, tinfo, status, q=q, fmt=fmt):
                q.put(pcm16(data, fmt, pa))  # в ffmpeg отдаём всегда 16 бит
                return (None, pa.paContinue)

            try:
                stream = p.open(format=fmt, channels=ch, rate=rate, frames_per_buffer=fpb,
                                input=True, input_device_index=dev["index"], stream_callback=callback)
            except Exception as e:
                errors.append(f"{dev['name']} {rate}/{ch} буфер {fpb} формат {fmt}: {e}")
                continue
            AUDIO_CACHE["ok"] = (dev["index"], rate, ch, fpb, fmt)

            def close(stream=stream):
                try:
                    stream.stop_stream()
                    stream.close()
                finally:
                    p.terminate()
            return rate, ch, q, close
    except Exception:
        p.terminate()
        raise
    p.terminate()
    AUDIO_CACHE["ok"] = None
    raise RuntimeError("\n".join(errors) or "не удалось открыть запись звука")


def open_soundcard():
    """Запасной способ записи звука: библиотека soundcard (сама подгоняет формат под устройство)."""
    import numpy as np
    import soundcard as scd
    spk = None
    if state.audio_device:
        want = state.audio_device.replace(" [Loopback]", "")
        spk = next((x for x in scd.all_speakers() if x.name == want), None)
        if spk is None:
            raise RuntimeError(f"выбранный источник звука не найден: {want}")
    else:
        spk = scd.default_speaker()
    mic = scd.get_microphone(spk.id, include_loopback=True)
    rate, ch = 48000, 2
    q, stop, ready, err = queue.Queue(), threading.Event(), threading.Event(), []

    def worker():
        try:
            with mic.recorder(samplerate=rate, channels=ch, blocksize=rate // 50) as rec:
                ready.set()
                while not stop.is_set():
                    data = rec.record(numframes=rate // 100)
                    q.put((np.clip(data, -1, 1) * 32767).astype("<i2").tobytes())
        except Exception as e:  # noqa: BLE001
            err.append(e)
            ready.set()
    threading.Thread(target=worker, daemon=True).start()
    ready.wait(3)
    if err:
        raise RuntimeError(str(err[0]))
    return rate, ch, q, stop.set


def open_loopback():
    """Открывает запись звука: сначала PortAudio, если не вышло — soundcard.
    Если ничего не подошло, минуту не пробуем снова, чтобы не задерживать трансляцию."""
    if not IS_WIN:
        raise RuntimeError("звук поддерживается только в Windows")
    if AUDIO_CACHE["fail_until"] > time.time():
        raise RuntimeError(AUDIO_CACHE["fail_msg"])
    errors = []
    for name, fn in (("PortAudio", open_portaudio), ("soundcard", open_soundcard)):
        try:
            return fn()
        except Exception as e:  # noqa: BLE001
            errors.append(f"[{name}] {e}")
    full = "\n".join(errors)
    first = errors[0].split("\n")[0]
    msg = first if len(first) <= 90 else first[:89] + "…"
    AUDIO_CACHE["fail_until"], AUDIO_CACHE["fail_msg"] = time.time() + 60, msg
    try:  # подробности — в лог, чтобы можно было разобраться
        with open(os.path.join(tempfile.gettempdir(), "screencast_audio.log"), "w", encoding="utf-8") as fh:
            fh.write(full)
    except OSError:
        pass
    raise RuntimeError(msg)


AUDIO_OPENER = open_loopback  # в тестах подменяется


def scale_pcm(chunk, vol):
    """Громкость для сырых 16-битных отсчётов (без numpy и audioop)."""
    if vol >= 100:
        return chunk
    if vol <= 0:
        return bytes(len(chunk))
    a = array("h")
    a.frombytes(chunk[:len(chunk) // 2 * 2])
    k = (vol / 100.0) ** 2  # так громкость на слух меняется ровнее
    return array("h", [int(s * k) for s in a]).tobytes()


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
                    try:  # уровень для индикатора в окне
                        pk = array("h")
                        pk.frombytes(chunk[:len(chunk) // 2 * 2])
                        state.audio_peak = max(map(abs, pk[::6])) / 32768.0 if pk else 0.0
                    except ValueError:
                        pass
                    chunk = scale_pcm(chunk, state.volume)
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
    try:
        probe_modes()
    except Exception as e:
        log_line(f"проверка захвата: ошибка {e}")
    finally:
        PROBE_READY.set()


def probe_modes():
    """Один раз при запуске: пробует каждый способ захвата настоящей командой (90 кадров, без звука)
    и запоминает, какой работает. Так телевизору не приходится ждать зависший способ."""
    if not FFMPEG:
        return
    encs = []
    for e in (HW["h264"], HW["hevc"]):
        if e and e not in encs:
            encs.append(e)
    if not encs and not IS_WIN:
        encs = ["libx264"]
    with mss.mss() as sct:
        geo = sct.monitors[min(1, len(sct.monitors) - 1)]
    for enc in encs:
        for mode in capture_modes(enc, geo, *fit(geo["width"], geo["height"], geo["width"], geo["height"])):
            if mode == "zerocopy":
                ow, oh = geo["width"], geo["height"]
            else:
                ow, oh = fit(geo["width"], geo["height"], 1920, 1080)
            cmd = build_cmd(mode, enc, 8000, geo, 1, ow, oh, 60, "ts", None)
            cmd = cmd[:-9] + ["-frames:v", "90", "-f", "null", "-"]
            t0 = time.time()
            ok, why = False, ""
            try:
                r = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                                   timeout=12, creationflags=NO_WINDOW)
                why = (r.stderr or "").strip().splitlines()[-1:] and (r.stderr or "").strip().splitlines()[-1] or ""
                ok = r.returncode == 0 and "dts" not in (r.stderr or "")
            except subprocess.TimeoutExpired:
                why = "завис"
            except Exception as e:
                why = str(e)
            log_line(f"проверка {enc}/{mode}: {'работает' if ok else 'НЕ работает'} "
                     f"({time.time() - t0:.1f} с) {'' if ok else why}")
            if ok:
                WORKING_MODE[enc] = mode
                MODE_BAD.discard((enc, mode))
                break
            MODE_BAD.add((enc, mode))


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
        # ровные 60 кадров/с с растущими метками времени; у gdigrab метки «прыгают», и видеокарта
        # (nvenc) останавливается с ошибкой «Generated dts does not increase» через несколько кадров
        vf.append(f"fps={fps}")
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
MODE_BAD = set()  # (кодировщик, способ) не прошёл проверку при запуске
MODE_FAIL = {}  # (кодировщик, способ захвата) -> когда он в последний раз упал сразу после запуска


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
    # способ, который недавно сразу падал, пробуем в последнюю очередь
    bad = [m for m in modes if time.time() - MODE_FAIL.get((enc, m), 0) < 300 or (enc, m) in MODE_BAD]
    return [m for m in modes if m not in bad] + bad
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


def local_nets():
    """Все IPv4-адреса компьютера в виде [(ip, маска)]. Нужны все: при VPN, WSL, VirtualBox и т.п.
    «основной» адрес по маршруту может оказаться не тем, что в домашней Wi-Fi сети."""
    found = []
    if IS_WIN:
        try:
            out = subprocess.run(["ipconfig"], capture_output=True, timeout=4,
                                 creationflags=0x08000000, stdin=subprocess.DEVNULL).stdout
            ip = None
            for line in out.decode("cp866", "ignore").splitlines():
                m = re.findall(r"\d{1,3}(?:\.\d{1,3}){3}", line)
                if not m:
                    continue
                if "IPv4" in line:
                    ip = m[-1]
                elif ip and m[-1].startswith("255."):
                    found.append((ip, m[-1]))
                    ip = None
        except Exception:
            pass
    extra = []
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        extra.append(s.getsockname()[0])
        s.close()
    except OSError:
        pass
    try:
        extra += socket.gethostbyname_ex(socket.gethostname())[2]
    except OSError:
        pass
    have = {ip for ip, _ in found}
    for ip in extra:
        if ip not in have:
            found.append((ip, "255.255.255.0"))
            have.add(ip)
    good = [(ip, m) for ip, m in found if not ip.startswith(("127.", "169.254.", "0."))]
    # сначала домашние диапазоны 192.168.*, VPN и виртуальные адаптеры — в конец
    route = extra[0] if extra else ""

    def rank(item):
        ip = item[0]
        private = ip.startswith(("192.168.", "10.", "172."))
        virtual = ip.startswith(("192.168.56.", "192.168.99.", "172.17.", "172.18.", "172.19."))
        tier = 0 if ip.startswith("192.168.") else (1 if ip.startswith("10.") else 2)
        return (not private, virtual, tier, ip != route)
    return sorted(good, key=rank)


def broadcast_of(ip, mask):
    try:
        a = socket.inet_aton(ip)
        m = socket.inet_aton(mask)
        return socket.inet_ntoa(bytes(x | (~y & 255) for x, y in zip(a, m)))
    except OSError:
        return ip.rsplit(".", 1)[0] + ".255"


def beacon_loop(port, gen):
    """Каждую секунду рассылает по ВСЕМ сетям «я здесь», чтобы ТВ нашёл компьютер сам."""
    socks = {}
    last_scan = 0.0
    nets = []
    while state.running and state.gen == gen:
        if time.time() - last_scan > 10:  # сеть могла смениться (Wi-Fi переподключился)
            last_scan = time.time()
            nets = local_nets()
        for ip, mask in nets:
            sock = socks.get(ip)
            if sock is None:
                sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
                try:
                    sock.bind((ip, 0))  # слать именно через этот адаптер
                except OSError:
                    pass
                socks[ip] = sock
            msg = f"SCREENCAST|{ip}|{port}".encode()
            for t in {"255.255.255.255", broadcast_of(ip, mask)}:
                try:
                    sock.sendto(msg, (t, DISCOVERY_PORT))
                except OSError:
                    pass
        time.sleep(1)
    for s in socks.values():
        s.close()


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
        if (line and not line.startswith("---") and "-hide_banner" not in line
                and not re.match(r"\d\d:\d\d:\d\d ", line)):  # свои строки времени пропускаем
            return line[:110]
    return "ffmpeg ничего не сообщил"


def read_first(proc, timeout):
    """Ждёт первые данные от ffmpeg не дольше timeout секунд. None — не дождались."""
    box = []

    def reader():
        try:
            box.append(os.read(proc.stdout.fileno(), 65536))
        except OSError:
            box.append(b"")
    t = threading.Thread(target=reader, daemon=True)
    t.start()
    t.join(timeout)
    return box[0] if box else None


def log_line(text):
    try:
        with open(os.path.join(tempfile.gettempdir(), "screencast_ffmpeg.log"), "a", encoding="utf-8") as fh:
            fh.write(f"{time.strftime('%H:%M:%S')} {text}\n")
    except OSError:
        pass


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
            state.last_ping, state.last_ping_ip = time.time(), self.client_address[0]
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
            t_start = time.time()
            HW_READY.wait(20)
            PROBE_READY.wait(25)
            log_line(f"v{VERSION}: запрос ТВ {self.path.split('?')[0]}?{urllib.parse.urlencode({k: v[0] for k, v in q.items()}, safe="@")}, "
                     f"ожидание проверки {time.time() - t_start:.1f} с")
            slow = []
            ver = state.preset_ver
            _, _, bw, bh, bf = PRESETS[state.preset]
            tv_caps = parse_caps(q, fmt)
            codec, enc, t, note = negotiate((bw, bh, bf), tv_caps)
            tv_txt = ", ".join(f"{'H.265' if k == 'hevc' else 'H.264'} {c[0]}×{c[1]}@{c[2]}" for k, c in tv_caps.items() if c)
            if note:
                note += f" (ТВ сообщил: {tv_txt})"
            with mss.mss() as sct:
                idx = min(state.monitor, len(sct.monitors) - 1)
                geo = sct.monitors[idx]
            out_w, out_h = fit(geo["width"], geo["height"], t[0], t[1])
            fps = t[2]
            kb = bitrate_kb(codec, out_w, out_h, fps)

            # звук компьютера (если не получится — идём дальше без него и говорим почему)
            audio = aq = None
            state.audio_error = ""
            if state.audio_on and "noaudio" in q:
                state.audio_error = "Звук выключен на этой попытке (ТВ не принял картинку со звуком)"
            elif state.audio_on:
                try:
                    rate, ch, aq, closer = AUDIO_OPENER()
                    audio = (rate, ch)
                except Exception as e:
                    state.audio_error = f"Звук недоступен: {e} (подробности: screencast_audio.log в %TEMP%)"
                log_line(f"звук: {'открыт' if audio else state.audio_error}, {time.time() - t_start:.1f} с")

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
                    t_mode = time.time()
                    data = read_first(proc, 8 if WORKING_MODE.get(enc) == mode else 14)
                    log_line(f"режим {mode}: первые данные через {time.time() - t_mode:.1f} с"
                             if data else f"режим {mode}: данных нет")
                    if data is None:
                        slow.append(mode)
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
            if slow:
                note = (note + " · " if note else "") + f"Захват «{slow[0]}» не ответил, взят другой"
            state.note = " · ".join(x for x in (note, state.audio_error) if x)
            state.audio_live = bool(feeder)
            self.wfile.write(data)
            fd = proc.stdout.fileno()
            used, t_stream = mode, time.time()
            while state.running and state.preset_ver == ver:
                data = os.read(fd, 65536)
                if not data:
                    if state.running and state.preset_ver == ver and time.time() - t_stream < 3:
                        # ffmpeg умер почти сразу: запоминаем, чтобы в следующий раз взять другой способ захвата
                        MODE_FAIL[(enc, used)] = time.time()
                        WORKING_MODE.pop(enc, None)
                        state.last_error = f"Захват «{used}» остановился сразу: " + tail_log()
                        log_line(f"режим {used} остановился через {time.time() - t_stream:.1f} с")
                    break
                self.wfile.write(data)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass
        except Exception as e:
            state.last_error = f"Ошибка трансляции: {e}"
        finally:
            state.audio_live = False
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
    nets = local_nets()
    return nets[0][0] if nets else "127.0.0.1"


# ---------------------------------------------------------------- логотип
LOGO_B64 = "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"  # значок окна (PNG 128x128, base64); создаётся скриптом tools/make_logo.py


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
    W = 520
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
        try:
            self.audio_names = AUDIO_LISTER()
        except Exception:
            self.audio_names = []
        self.H = self.compute_h()
        self.sliders, self.drag, self.dragfrac = {}, None, {}
        self.meter_y, self.peak_disp = 0, 0.0
        self.started = 0.0

        try:  # масштаб Windows (125%, 150%...): окно рисуем в базовых координатах и растягиваем
            self.base_S = max(1.0, min(3.0, float(os.environ.get("SC_SCALE") or root.winfo_fpixels("1i") / 96)))
        except Exception:
            self.base_S = 1.0
        # окно крупнее по умолчанию: во сколько раз — зависит от размера экрана (Ctrl и +/− меняют)
        try:
            sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
            auto = min(1.5, 0.88 * sh / (self.H * self.base_S), 0.9 * sw / (self.W * self.base_S))
        except Exception:
            auto = 1.0
        self.zoom = max(1.0, float(os.environ.get("SC_ZOOM") or auto))
        self.S = self.base_S * self.zoom
        root.tk.call("tk", "scaling", self.S * 96 / 72)
        root.title(f"ScreenCast {VERSION}")
        try:  # значок окна и панели задач
            self._icon = tk.PhotoImage(data=LOGO_B64)
            root.iconphoto(True, self._icon)
        except Exception:
            pass
        root.geometry(f"{int(self.W * self.S)}x{int(self.H * self.S)}")
        root.resizable(False, False)
        root.configure(bg=BG)
        self.dark_titlebar()

        c = self.c = tk.Canvas(root, width=int(self.W * self.S), height=int(self.H * self.S), bg=BG,
                               highlightthickness=0, bd=0)
        c.pack()
        c.bind("<Button-1>", self.on_click)
        c.bind("<B1-Motion>", self.on_drag)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<Motion>", self.on_motion)
        for seq, step in (("<Control-plus>", .1), ("<Control-equal>", .1), ("<Control-KP_Add>", .1),
                          ("<Control-minus>", -.1), ("<Control-KP_Subtract>", -.1)):
            root.bind(seq, lambda e, st=step: self.zoom_by(st))
        root.bind("<Control-MouseWheel>", lambda e: self.zoom_by(.1 if e.delta > 0 else -.1))

        threading.Thread(target=detect_hw, daemon=True).start()
        self.draw_static()
        self.draw_dynamic()
        root.protocol("WM_DELETE_WINDOW", self.close)
        self.apply_settings()
        self.animate()
        self.tick()

    # ---------- размер окна ----------
    def compute_h(self):
        y = 692  # низ блоков «качество» и «звук»
        if self.audio_names:
            y += 72
        if self.n_monitors > 1:
            y += 90
        return y + 48

    def resize_window(self):
        """Перерисовывает окно под новый масштаб или число строк."""
        self.H = self.compute_h()
        self.S = self.base_S * self.zoom
        self.root.tk.call("tk", "scaling", self.S * 96 / 72)
        self.c.config(width=int(self.W * self.S), height=int(self.H * self.S))
        self.root.geometry(f"{int(self.W * self.S)}x{int(self.H * self.S)}")
        self.c.delete("all")
        self.draw_static()
        self._btn_key = None
        self.draw_dynamic()
        self.draw_button()

    def zoom_by(self, step):
        self.zoom = max(0.8, min(2.2, round(self.zoom + step, 2)))
        self.resize_window()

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

        self.sliders = {}
        qf = self.frac("q")
        qi = min(len(PRESETS) - 1, int(round(qf * (len(PRESETS) - 1))))
        y0 = 526
        self.slider_head(y0, "КАЧЕСТВО", PRESETS[qi][1])
        self.slider("q", y0 + 32, qf, len(PRESETS))
        for i, p in enumerate(PRESETS):
            x = self.SX1 + (self.SX2 - self.SX1) * i / (len(PRESETS) - 1)
            c.create_text(x, y0 + 58, text=p[0], fill=TEXT if i == qi else MUTED,
                          font=("Segoe UI", 10, "bold" if i == qi else "normal"), tags="dyn")
        y0 += 94

        vf = self.frac("vol")
        self.meter_y = y0
        self.slider_head(y0, "ГРОМКОСТЬ", f"{int(round(vf * 100 / 5)) * 5} %" if vf > 0 else "выключен")
        self.slider("vol", y0 + 30, vf, None)
        y0 += 72

        if self.audio_names:
            n = len(self.audio_names) + 1
            si = int(round(self.frac("src") * (n - 1)))
            self.slider_head(y0, "ИСТОЧНИК ЗВУКА", "по умолчанию" if si == 0 else short_dev(self.audio_names[si - 1]))
            self.slider("src", y0 + 30, self.frac("src"), n)
            y0 += 72

        if self.n_monitors > 1:
            mi = int(round(self.frac("mon") * (self.n_monitors - 1))) + 1
            self.slider_head(y0, "МОНИТОР", f"№ {mi}")
            self.slider("mon", y0 + 32, self.frac("mon"), self.n_monitors)
            for m in range(1, self.n_monitors + 1):
                x = self.SX1 + (self.SX2 - self.SX1) * (m - 1) / (self.n_monitors - 1)
                c.create_text(x, y0 + 58, text=str(m), fill=TEXT if m == mi else MUTED,
                              font=("Segoe UI", 10, "bold" if m == mi else "normal"), tags="dyn")

        # пояснение: что реально получилось / чем кодируем
        if state.note and state.tv_viewers:
            ntxt, ncol = state.note, WARN
        elif live and not state.tv_viewers and not state.viewers and time.time() - state.last_ping < 6:
            ntxt, ncol = f"Телевизор нашёл компьютер ({state.last_ping_ip}), подключаюсь…", OK
        elif live and not state.tv_viewers and not state.viewers and time.time() - self.started > 15:
            ntxt, ncol = ("Телевизор пока не находит компьютер. Проверьте, что оба в одной Wi-Fi сети, "
                          "и разрешите ScreenCast в брандмауэре Windows (частные и общедоступные сети)."), WARN
        else:
            ntxt, ncol = self.idle_note()
        c.create_text(W // 2, self.H - 54, text=ntxt, fill=ncol, width=(self.W - 60) * self.S,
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

    SX1, SX2 = 52, 468  # края ползунков

    def frac(self, key):
        """Положение ползунка 0..1: пока тянем — под курсором, иначе по настройкам."""
        if self.drag == key and key in self.dragfrac:
            return self.dragfrac[key]
        if key == "q":
            return state.preset / (len(PRESETS) - 1)
        if key == "vol":
            return state.volume / 100.0
        if key == "src":
            i = self.audio_names.index(state.audio_device) + 1 if state.audio_device in self.audio_names else 0
            return i / max(1, len(self.audio_names))
        return (self.monitor - 1) / max(1, self.n_monitors - 1)

    def slider_head(self, y, title, value):
        self.c.create_text(self.SX1 - 16, y, text=title, anchor="w", fill=MUTED,
                           font=("Segoe UI", 9, "bold"), tags="dyn")
        self.c.create_text(self.SX2 + 16, y, text=value, anchor="e", fill=TEXT,
                           font=("Segoe UI", 11, "bold"), tags="dyn")

    def slider(self, key, y, f, stops):
        c, x1, x2, S = self.c, self.SX1, self.SX2, self.S
        kx = x1 + (x2 - x1) * f
        hot = self.drag == key or self.hover == ("sl", key)
        c.create_line(x1, y, x2, y, fill=CARD_HI, width=8 * S, capstyle="round", tags="dyn")
        if kx > x1:
            c.create_line(x1, y, kx, y, fill=mix(ACCENT_DEEP, ACCENT, 0.45), width=8 * S,
                          capstyle="round", tags="dyn")
        if stops:
            for i in range(stops):
                tx = x1 + (x2 - x1) * i / (stops - 1)
                c.create_oval(tx - 4, y - 4, tx + 4, y + 4,
                              fill=mix(ACCENT_DEEP, ACCENT, 0.45) if tx <= kx + 1 else BG,
                              outline=CARD_HI, width=1, tags="dyn")
        if hot:
            for r, k in ((23, 0.10), (18, 0.2)):
                c.create_oval(kx - r, y - r, kx + r, y + r, fill=mix(BG, ACCENT, k), outline="", tags="dyn")
        r = 12 if hot else 11
        c.create_oval(kx - r, y - r, kx + r, y + r, fill=TEXT, outline=ACCENT, width=3, tags="dyn")
        self.sliders[key] = (x1, x2, y)

    def slider_at(self, x, y):
        for key, (x1, x2, sy) in self.sliders.items():
            if x1 - 16 <= x <= x2 + 16 and abs(y - sy) <= 22:
                return key
        return None

    # ---------- события ----------
    def hit_at(self, x, y):
        if (x - self.CX) ** 2 + (y - self.CY) ** 2 <= (self.R + 6) ** 2:
            return ("power",), self.toggle
        for x1, y1, x2, y2, cb in self.hits:
            if x1 <= x <= x2 and y1 <= y <= y2:
                return ("area", x1, y1), cb
        return None, None

    def on_click(self, e):
        ex, ey = e.x / self.S, e.y / self.S
        key = self.slider_at(ex, ey)
        if key:
            self.drag = key
            self.on_drag(e)
            return
        _, cb = self.hit_at(ex, ey)
        if cb:
            cb()

    def on_drag(self, e):
        key = self.drag
        if not key or key not in self.sliders:
            return
        x1, x2, _ = self.sliders[key]
        f = max(0.0, min(1.0, (e.x / self.S - x1) / (x2 - x1)))
        self.dragfrac[key] = f
        if key == "vol":  # громкость меняется сразу, без перезапуска потока
            state.volume = int(round(f * 20)) * 5
        self.draw_dynamic()

    def on_release(self, e):
        key, self.drag = self.drag, None
        if not key:
            return
        f = self.dragfrac.pop(key, None)
        if f is not None:
            if key == "q":
                i = int(round(f * (len(PRESETS) - 1)))
                if i != state.preset:
                    self.set_preset(i)
            elif key == "mon":
                m = int(round(f * (self.n_monitors - 1))) + 1
                if m != self.monitor:
                    self.set_monitor(m)
            elif key == "src":
                i = int(round(f * len(self.audio_names)))
                dev = self.audio_names[i - 1] if i > 0 else None
                if dev != state.audio_device:
                    state.audio_device = dev
                    AUDIO_CACHE["ok"], AUDIO_CACHE["fail_until"] = None, 0.0
                    state.preset_ver += 1  # поток перезапустится с новым источником
        self.draw_dynamic()

    def on_motion(self, e):
        ex, ey = e.x / self.S, e.y / self.S
        key, cb = self.hit_at(ex, ey)
        sk = self.slider_at(ex, ey)
        self.c.configure(cursor="hand2" if (cb or sk) else "")
        new = key if key == ("power",) else (("sl", sk) if sk else None)
        if new != self.hover and not self.drag:
            self.hover = new
            self.draw_dynamic()

    # ---------- действия ----------
    def set_preset(self, i):
        state.preset = i
        state.preset_ver += 1  # ТВ-поток перезапустится с новым качеством
        self.apply_settings()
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
        self.started = time.time()
        try:  # устройства могли подключить или отключить
            names = AUDIO_LISTER()
            if names != self.audio_names:
                self.audio_names = names
                if state.audio_device not in names:
                    state.audio_device = None
                self.resize_window()
        except Exception:
            pass
        self.apply_settings()
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        threading.Thread(target=capture_loop, args=(gen,), daemon=True).start()
        ip = local_ip()
        threading.Thread(target=beacon_loop, args=(self.PORT, gen), daemon=True).start()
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
    def draw_meter(self):
        """Индикатор: идёт ли звук с компьютера в ffmpeg (помогает понять, где пропал звук)."""
        c, S = self.c, self.S
        c.delete("meter")
        if not state.running or not state.tv_viewers or not self.meter_y:
            return
        x1, x2, y = 150, 300, self.meter_y
        if not state.audio_live:
            c.create_text(x1 * S, y * S, text="звук не передаётся", anchor="w", fill=MUTED,
                          font=("Segoe UI", 9), tags="meter")
            return
        self.peak_disp = max(state.audio_peak, self.peak_disp * 0.85)
        lvl = min(1.0, self.peak_disp ** 0.5)
        c.create_rectangle(x1 * S, (y - 4) * S, x2 * S, (y + 4) * S, fill=CARD_HI, outline="", tags="meter")
        if lvl > 0.01:
            c.create_rectangle(x1 * S, (y - 4) * S, (x1 + (x2 - x1) * lvl) * S, (y + 4) * S,
                               fill=OK, outline="", tags="meter")

    def animate(self):
        live = state.running
        self.draw_meter()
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
