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
import androidx.media3.common.Player
import androidx.media3.exoplayer.DefaultLoadControl
import androidx.media3.exoplayer.ExoPlayer
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.InetSocketAddress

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
 * ScreenCast TV: слушает UDP-маяк от программы на ПК и сам открывает трансляцию.
 * Показывает настоящее видео (H.265/H.264, до 4K 60 к/с). Если видео не запустилось,
 * переключается на запасной поток из картинок. Если автопоиск не сработал,
 * можно ввести IP вручную пультом.
 */
class MainActivity : Activity() {

    private val port = 50505
    private val ui = Handler(Looper.getMainLooper())
    private lateinit var root: FrameLayout
    private lateinit var panel: LinearLayout
    private lateinit var status: TextView
    private lateinit var ipInput: EditText
    private lateinit var web: WebView
    private lateinit var video: SurfaceView
    private var player: ExoPlayer? = null
    private var socket: DatagramSocket? = null
    private var lock: WifiManager.MulticastLock? = null
    private var host = ""
    private var hostPort = 8080
    private var failCount = 0
    private var rendered = false
    @Volatile private var searching = true
    @Volatile private var connected = false

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()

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
            settings.loadWithOverviewMode = true
            settings.useWideViewPort = true
            webViewClient = object : WebViewClient() {
                override fun onReceivedError(
                    view: WebView?, errorCode: Int, description: String?, failingUrl: String?
                ) {
                    // Компьютер остановил трансляцию — возвращаемся к поиску
                    runOnUiThread { showSearch("Трансляция остановлена. Ищем компьютер…") }
                }
            }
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
                if (ip.isNotEmpty()) open(ip, 8080)
                true
            }
        }
        panel.addView(ipInput, LinearLayout.LayoutParams(dp(320), -2))

        root.addView(panel, FrameLayout.LayoutParams(-1, -1))
        setContentView(root)

        val wifi = applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
        lock = wifi.createMulticastLock("screencast").apply {
            setReferenceCounted(true)
            acquire()
        }
        startListening()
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

    // ---------- поиск компьютера ----------
    private fun startListening() {
        searching = true
        Thread {
            try {
                val s = DatagramSocket(null).apply {
                    reuseAddress = true
                    broadcast = true
                    bind(InetSocketAddress(port))
                }
                socket = s
                val buf = ByteArray(256)
                while (searching) {
                    val p = DatagramPacket(buf, buf.size)
                    s.receive(p)
                    val parts = String(p.data, 0, p.length).split("|")
                    if (parts.size == 3 && parts[0] == "SCREENCAST" && !connected) {
                        val ip = parts[1]
                        val prt = parts[2].toIntOrNull() ?: 8080
                        runOnUiThread { open(ip, prt) }
                    }
                }
            } catch (_: Exception) {
            }
        }.start()
    }

    // ---------- воспроизведение ----------
    private fun open(ip: String, prt: Int) {
        connected = true
        host = ip
        hostPort = prt
        failCount = 0
        rendered = false
        startLive()
    }

    private fun ensurePlayer(): ExoPlayer {
        player?.let { return it }
        val lc = DefaultLoadControl.Builder()
            .setBufferDurationsMs(300, 600, 100, 200)  // маленький буфер = маленькая задержка
            .build()
        val p = ExoPlayer.Builder(this).setLoadControl(lc).build()
        p.setVideoSurfaceView(video)
        p.addListener(object : Player.Listener {
            override fun onRenderedFirstFrame() {
                rendered = true
                failCount = 0
            }

            override fun onPlaybackStateChanged(state: Int) {
                // Поток закончился (например, на ПК сменили качество) — подключаемся заново
                if (state == Player.STATE_ENDED && connected) ui.postDelayed({ if (connected) startLive() }, 300)
            }

            override fun onPlayerError(error: PlaybackException) = onLiveFailed()
        })
        player = p
        return p
    }

    private fun startLive() {
        if (!connected) return
        panel.visibility = View.GONE
        web.visibility = View.GONE
        video.visibility = View.VISIBLE
        val url = "http://$host:$hostPort/live.ts?${caps()}"
        val p = ensurePlayer()
        p.setMediaItem(MediaItem.Builder().setUri(url).setMimeType(MimeTypes.VIDEO_MP2T).build())
        p.prepare()
        p.playWhenReady = true
    }

    private fun onLiveFailed() {
        if (!connected) return
        failCount++
        if (failCount <= 3) {
            ui.postDelayed({ if (connected) startLive() }, 1000)
        } else if (!rendered) {
            // Видео ни разу не запустилось — пробуем запасной поток из картинок
            player?.stop()
            video.visibility = View.GONE
            web.visibility = View.VISIBLE
            web.loadUrl("http://$host:$hostPort/")
        } else {
            showSearch("Трансляция остановлена. Ищем компьютер…")
        }
    }

    private fun showSearch(msg: String) {
        connected = false
        rendered = false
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
        socket?.close()
        lock?.release()
        player?.release()
        player = null
        super.onDestroy()
    }
}
