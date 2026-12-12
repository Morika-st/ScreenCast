package com.screencast.tv

import android.annotation.SuppressLint
import android.app.Activity
import android.content.Context
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.media.MediaCodecList
import android.net.wifi.WifiManager
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.view.Gravity
import android.view.KeyEvent
import android.view.SurfaceView
import android.view.View
import android.view.WindowManager
import android.view.inputmethod.EditorInfo
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.TextView
import androidx.media3.common.MediaItem
import androidx.media3.common.MimeTypes
import androidx.media3.common.PlaybackException
import androidx.media3.common.PlaybackParameters
import androidx.media3.common.Player
import androidx.media3.common.VideoSize
import androidx.media3.exoplayer.DefaultLoadControl
import androidx.media3.exoplayer.ExoPlayer
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.HttpURLConnection
import java.net.Inet4Address
import java.net.InetSocketAddress
import java.net.NetworkInterface
import java.net.URL
import java.util.Collections
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicBoolean

/** Анимированная иконка поиска: расходящиеся фиолетовые кольца и значок телевизора. */
class PulseView(context: Context) : View(context) {
    private val ring = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE
        strokeWidth = 4f
    }
    private val core = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.FILL
        color = Color.parseColor("#7b3fe4")
    }
    private val icon = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE
        strokeWidth = 7f
        strokeCap = Paint.Cap.ROUND
        color = Color.WHITE
    }
    private var t = 0f

    override fun onDraw(canvas: Canvas) {
        val cx = width / 2f
        val cy = height / 2f
        val maxR = minOf(width, height) / 2f
        t += 0.010f
        for (i in 0 until 3) {
            val p = (t + i / 3f) % 1f
            ring.color = Color.argb(((1f - p) * 170).toInt(), 199, 125, 255)
            canvas.drawCircle(cx, cy, maxR * 0.34f + maxR * 0.66f * p, ring)
        }
        canvas.drawCircle(cx, cy, maxR * 0.32f, core)
        val w = maxR * 0.17f
        val h = maxR * 0.11f
        canvas.drawRoundRect(cx - w, cy - h - 6f, cx + w, cy + h - 6f, 10f, 10f, icon)
        canvas.drawLine(cx - w * 0.45f, cy + h + 10f, cx + w * 0.45f, cy + h + 10f, icon)
        postInvalidateOnAnimation()
    }
}

/**
 * ScreenCast TV.
 * Компьютер ищется двумя способами сразу: по UDP-маяку и сканированием домашней сети
 * (второй работает, даже если роутер режет широковещательные пакеты).
 * Показывает настоящее видео (H.265/H.264, до 4K 60 к/с). Если картинка не пошла за 7 секунд,
 * качество автоматически снижается, а в крайнем случае открывается страница в браузерном режиме.
 * Причина проблемы пишется на экране внизу.
 */
class MainActivity : Activity() {

    private val beaconPort = 50505
    private val pcPort = 8080
    private val ui = Handler(Looper.getMainLooper())
    private lateinit var root: FrameLayout
    private lateinit var panel: LinearLayout
    private lateinit var status: TextView
    private lateinit var ipInput: EditText
    private lateinit var web: WebView
    private lateinit var video: SurfaceView
    private lateinit var debug: TextView
    private var player: ExoPlayer? = null
    private var socket: DatagramSocket? = null
    private var lock: WifiManager.MulticastLock? = null
    private var host = ""
    private var hostPort = 8080
    private val VERSION = "2026.12.12-1"
    private var attempt = 0          // 0 = как есть, 1 = до 1080p60 H.264, 2 = до 720p30 H.264
    private var failCount = 0
    private var rendered = false     // кадр текущей попытки уже показан
    private var everRendered = false // с этого подключения хоть раз была картинка
    @Volatile private var searching = true
    @Volatile private var connected = false

    private val retryRun = Runnable { if (connected) startLive() }
    private var watchStart = 0L
    private val watchRun: Runnable = Runnable {
        if (connected && !rendered) {
            val waited = System.currentTimeMillis() - watchStart
            // компьютер ещё готовит поток (идёт буферизация): ждём, а не снижаем качество зря,
            // иначе каждый новый запрос заставляет компьютер начинать всё заново
            if (player?.playbackState == Player.STATE_BUFFERING && waited < 12000) {
                say("Компьютер готовит картинку… ${waited / 1000} с", 4)
                ui.postDelayed(watchRun, 3000)
            } else {
                onLiveFailed("картинка не пришла за ${waited / 1000} с")
            }
        }
    }
    private val hideDebug = Runnable { debug.visibility = View.GONE }

    // Защита от накопления задержки: после сбоя Wi-Fi плеер набирает запас кадров и потом
    // играет с этой задержкой. Пока запас больше нужного, проигрываем чуть быстрее (звук без смены тона).
    private var speed = 1f
    private val syncRun = object : Runnable {
        override fun run() {
            val p = player
            if (p != null && connected && rendered) {
                val lag = p.totalBufferedDuration
                val s = when {
                    lag > 1500 -> 1.5f
                    lag > 800 -> 1.25f
                    lag > 400 -> 1.1f
                    lag < 200 -> 1f
                    else -> speed
                }
                if (s != speed) {
                    speed = s
                    p.setPlaybackParameters(PlaybackParameters(s))
                }
            }
            ui.postDelayed(this, 250)
        }
    }

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()

    private fun say(msg: String, seconds: Long = 8) {
        debug.text = msg
        debug.visibility = View.VISIBLE
        ui.removeCallbacks(hideDebug)
        ui.postDelayed(hideDebug, seconds * 1000)
    }

    @SuppressLint("SetJavaScriptEnabled")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)

        root = FrameLayout(this).apply { setBackgroundColor(Color.BLACK) }

        video = SurfaceView(this).apply { visibility = View.GONE }
        root.addView(video, FrameLayout.LayoutParams(-1, -1))

        web = WebView(this).apply {
            setBackgroundColor(Color.BLACK)
            settings.javaScriptEnabled = true
            settings.mediaPlaybackRequiresUserGesture = false
            settings.loadWithOverviewMode = true
            settings.useWideViewPort = true
            webViewClient = object : WebViewClient() {}
            visibility = View.GONE
        }
        root.addView(web, FrameLayout.LayoutParams(-1, -1))

        panel = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            setPadding(dp(48), dp(24), dp(48), dp(24))
            background = GradientDrawable(
                GradientDrawable.Orientation.TL_BR,
                intArrayOf(Color.parseColor("#3a0f6b"), Color.parseColor("#14082a"), Color.parseColor("#0d0716"))
            )
        }

        panel.addView(PulseView(this), LinearLayout.LayoutParams(dp(220), dp(220)))

        panel.addView(TextView(this).apply {
            text = "ScreenCast"
            textSize = 44f
            typeface = Typeface.DEFAULT_BOLD
            setTextColor(Color.WHITE)
            gravity = Gravity.CENTER
        })

        status = TextView(this).apply {
            text = "Ищем компьютер в сети…"
            textSize = 24f
            setTextColor(Color.parseColor("#c77dff"))
            gravity = Gravity.CENTER
            setPadding(0, dp(10), 0, dp(6))
        }
        panel.addView(status)

        panel.addView(TextView(this).apply {
            text = "Запустите ScreenCast на компьютере и нажмите кнопку"
            textSize = 17f
            setTextColor(Color.parseColor("#8f7fb0"))
            gravity = Gravity.CENTER
            setPadding(0, 0, 0, dp(28))
        })

        panel.addView(TextView(this).apply {
            text = "Не находит? Введите IP компьютера и нажмите OK на пульте"
            textSize = 15f
            setTextColor(Color.parseColor("#8f7fb0"))
            gravity = Gravity.CENTER
            setPadding(0, 0, 0, dp(8))
        })

        ipInput = EditText(this).apply {
            hint = "192.168.1.45"
            textSize = 24f
            setTextColor(Color.WHITE)
            setHintTextColor(Color.parseColor("#5d4f7a"))
            gravity = Gravity.CENTER
            setSingleLine()
            imeOptions = EditorInfo.IME_ACTION_GO
            background = GradientDrawable().apply {
                setColor(Color.parseColor("#1a1030"))
                cornerRadius = dp(14).toFloat()
                setStroke(dp(2), Color.parseColor("#7b3fe4"))
            }
            setPadding(dp(16), dp(10), dp(16), dp(10))
            setOnEditorActionListener { v, _, _ ->
                val ip = v.text.toString().trim()
                if (ip.isNotEmpty()) open(ip, pcPort)
                true
            }
        }
        panel.addView(ipInput, LinearLayout.LayoutParams(dp(320), -2))

        root.addView(panel, FrameLayout.LayoutParams(-1, -1))

        // подсказка внизу экрана: что сейчас происходит и почему нет картинки
        debug = TextView(this).apply {
            textSize = 16f
            setTextColor(Color.parseColor("#e9d8ff"))
            setBackgroundColor(Color.parseColor("#aa14082a"))
            setPadding(dp(14), dp(8), dp(14), dp(8))
            visibility = View.GONE
        }
        root.addView(debug, FrameLayout.LayoutParams(-2, -2, Gravity.BOTTOM or Gravity.START))

        setContentView(root)

        val wifi = applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
        lock = wifi.createMulticastLock("screencast").apply {
            setReferenceCounted(true)
            acquire()
        }
        startBeaconListener()
        startScanner()
    }

    // ---------- что умеет декодировать этот телевизор ----------
    private fun best(mime: String): String {
        val tries = listOf(
            Triple(3840, 2160, 60), Triple(3840, 2160, 30), Triple(2560, 1440, 60),
            Triple(1920, 1080, 60), Triple(1920, 1080, 30), Triple(1280, 720, 30)
        )
        return try {
            val infos = MediaCodecList(MediaCodecList.REGULAR_CODECS).codecInfos
                .filter { !it.isEncoder && it.supportedTypes.any { t -> t.equals(mime, true) } }
            for ((w, h, f) in tries) {
                for (info in infos) {
                    val vc = info.getCapabilitiesForType(mime).videoCapabilities ?: continue
                    if (vc.areSizeAndRateSupported(w, h, f.toDouble())) return "${w}x${h}@${f}"
                }
            }
            ""
        } catch (_: Exception) {
            ""
        }
    }

    private fun caps() = "h264=${best("video/avc")}&hevc=${best("video/hevc")}"

    // ---------- поиск компьютера: способ 1, UDP-маяк ----------
    private fun startBeaconListener() {
        searching = true
        Thread {
            try {
                val s = DatagramSocket(null).apply {
                    reuseAddress = true
                    broadcast = true
                    bind(InetSocketAddress(beaconPort))
                }
                socket = s
                val buf = ByteArray(256)
                while (searching) {
                    val p = DatagramPacket(buf, buf.size)
                    s.receive(p)
                    val parts = String(p.data, 0, p.length).split("|")
                    if (parts.size == 3 && parts[0] == "SCREENCAST" && !connected) {
                        // адрес берём у отправителя пакета: он точно достижим из этой сети
                        val ip = p.address?.hostAddress ?: parts[1]
                        val prt = parts[2].toIntOrNull() ?: pcPort
                        runOnUiThread { if (!connected) open(ip, prt) }
                    }
                }
            } catch (_: Exception) {
            }
        }.start()
    }

    // ---------- поиск компьютера: способ 2, сканирование сети ----------
    // все свои адреса (Wi-Fi и кабель могут быть одновременно)
    private fun localIpv4s(): List<String> = try {
        Collections.list(NetworkInterface.getNetworkInterfaces())
            .filter { it.isUp && !it.isLoopback }
            .flatMap { Collections.list(it.inetAddresses) }
            .filterIsInstance<Inet4Address>()
            .filter { it.isSiteLocalAddress }
            .mapNotNull { it.hostAddress }
    } catch (_: Exception) {
        emptyList()
    }

    private fun probe(ip: String): Boolean = try {
        val c = URL("http://$ip:$pcPort/ping").openConnection() as HttpURLConnection
        c.connectTimeout = 300
        c.readTimeout = 600
        val ok = c.responseCode == 200 && c.inputStream.bufferedReader().readText().trim() == "SCREENCAST"
        c.disconnect()
        ok
    } catch (_: Exception) {
        false
    }

    private fun startScanner() {
        Thread {
            while (searching) {
                if (!connected) {
                    // 1) адрес, к которому подключались в прошлый раз: обычно находится мгновенно
                    val last = getSharedPreferences("sc", MODE_PRIVATE).getString("last", null)
                    if (last != null && probe(last) && !connected) {
                        runOnUiThread { if (!connected) open(last, pcPort) }
                    }
                    // 2) перебор всех адресов в каждой своей сети
                    val mine = localIpv4s()
                    if (!connected && mine.isNotEmpty()) {
                        val pool = Executors.newFixedThreadPool(48)
                        val found = AtomicBoolean(false)
                        for (me in mine) {
                            val prefix = me.substringBeforeLast('.')
                            for (i in 1..254) {
                                val ip = "$prefix.$i"
                                if (ip == me) continue
                                pool.execute {
                                    if (!found.get() && !connected && probe(ip) && found.compareAndSet(false, true)) {
                                        runOnUiThread { if (!connected) open(ip, pcPort) }
                                    }
                                }
                            }
                        }
                        pool.shutdown()
                        pool.awaitTermination(10, TimeUnit.SECONDS)
                    }
                }
                try {
                    Thread.sleep(2000)
                } catch (_: InterruptedException) {
                }
            }
        }.start()
    }

    // ---------- воспроизведение ----------
    private fun open(ip: String, prt: Int) {
        getSharedPreferences("sc", MODE_PRIVATE).edit().putString("last", ip).apply()
        connected = true
        host = ip
        hostPort = prt
        attempt = 0
        failCount = 0
        everRendered = false
        startLive()
    }

    private fun ensurePlayer(): ExoPlayer {
        player?.let { return it }
        val lc = DefaultLoadControl.Builder()
            .setBufferDurationsMs(200, 400, 60, 120)  // маленький буфер = маленькая задержка
            .build()
        val p = ExoPlayer.Builder(this).setLoadControl(lc).build()
        p.setVideoSurfaceView(video)
        p.addListener(object : Player.Listener {
            override fun onRenderedFirstFrame() {
                rendered = true
                everRendered = true
                failCount = 0
                ui.removeCallbacks(watchRun)
            }

            override fun onVideoSizeChanged(videoSize: VideoSize) {
                if (videoSize.width > 0) say("${videoSize.width}×${videoSize.height}", 4)
            }

            override fun onPlaybackStateChanged(state: Int) {
                // Поток закончился (например, на ПК сменили качество) — подключаемся заново
                if (state == Player.STATE_ENDED && connected) scheduleRetry(300)
            }

            override fun onPlayerError(error: PlaybackException) =
                onLiveFailed("плеер: ${error.errorCodeName}")
        })
        player = p
        return p
    }

    private fun scheduleRetry(delayMs: Long) {
        ui.removeCallbacks(retryRun)
        ui.postDelayed(retryRun, delayMs)
    }

    // 0: как есть, со звуком; 1: то же без звука (проверка, не мешает ли звук плееру);
    // 2: без звука до 1080p60; 3: без звука до 720p30; дальше — браузерный режим
    private fun capParam() = when (attempt) {
        0 -> ""
        1 -> "&noaudio=1"
        2 -> "&noaudio=1&cap=1080p60"
        else -> "&noaudio=1&cap=720p30"
    }

    private fun startLive() {
        if (!connected) return
        rendered = false
        panel.visibility = View.GONE
        web.visibility = View.GONE
        video.visibility = View.VISIBLE
        val url = "http://$host:$hostPort/live.ts?${caps()}${capParam()}"
        say("Подключаюсь к $host… (попытка ${attempt + 1}${if (attempt >= 1) ", без звука" else ""}) · v$VERSION", 10)
        val p = ensurePlayer()
        speed = 1f
        p.setPlaybackParameters(PlaybackParameters(1f))
        ui.removeCallbacks(syncRun)
        ui.postDelayed(syncRun, 1000)
        p.setMediaItem(MediaItem.Builder().setUri(url).setMimeType(MimeTypes.VIDEO_MP2T).build())
        p.prepare()
        p.playWhenReady = true
        ui.removeCallbacks(watchRun)
        watchStart = System.currentTimeMillis()
        ui.postDelayed(watchRun, 7000)
    }

    private fun onLiveFailed(reason: String) {
        if (!connected) return
        ui.removeCallbacks(watchRun)
        if (everRendered) {
            // Картинка была, потом пропала (компьютер остановил трансляцию)
            failCount++
            if (failCount <= 3) {
                say("Потеряна связь, переподключаюсь… ($reason)", 6)
                scheduleRetry(1000)
            } else {
                showSearch("Трансляция остановлена. Ищем компьютер…")
            }
        } else {
            // Картинка так и не появилась: снижаем качество, в конце — браузерный режим
            attempt++
            // запасной браузерный режим (с большой задержкой) — только в самом конце, после нескольких попыток
            if (attempt <= 3) {
                say("Не получилось ($reason). " + (if (attempt == 1) "Пробую без звука…" else "Снижаю качество…"), 8)
                player?.stop()
                scheduleRetry(600)
            } else {
                say("Видео не пошло ($reason). Открываю запасной режим", 12)
                player?.stop()
                video.visibility = View.GONE
                web.visibility = View.VISIBLE
                web.loadUrl("http://$host:$hostPort/")
            }
        }
    }

    private fun showSearch(msg: String) {
        connected = false
        rendered = false
        ui.removeCallbacks(watchRun)
        ui.removeCallbacks(retryRun)
        ui.removeCallbacks(syncRun)
        player?.stop()
        video.visibility = View.GONE
        web.loadUrl("about:blank")
        web.visibility = View.GONE
        status.text = msg
        panel.visibility = View.VISIBLE
    }

    override fun onKeyDown(keyCode: Int, event: KeyEvent?): Boolean {
        // «Назад» во время трансляции возвращает на экран поиска
        if (keyCode == KeyEvent.KEYCODE_BACK && connected) {
            showSearch("Ищем компьютер…")
            return true
        }
        return super.onKeyDown(keyCode, event)
    }

    override fun onDestroy() {
        searching = false
        connected = false
        ui.removeCallbacksAndMessages(null)
        socket?.close()
        lock?.release()
        player?.release()
        player = null
        super.onDestroy()
    }
}
