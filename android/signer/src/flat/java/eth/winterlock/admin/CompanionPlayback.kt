package eth.winterlock.admin

import android.media.AudioAttributes
import android.media.AudioFormat
import android.media.AudioTrack
import android.os.SystemClock
import java.util.concurrent.Executor

/** Explicit, repeatable playback of a single already prepared local demo reply.
 * The worker owns the track. Cancellation invalidates both writes and queued UI updates. */
internal class CompanionPlayback(page: Page, bytes: ByteArray, private val work: Executor) {
    private val audio = CompanionAudio(bytes)
    @Volatile private var active: Any? = null

    init {
        page.heading("SEND TO THE COMPUTER")
        val seconds = (audio.durationMs + 999) / 1000
        val duration = if (seconds >= 60) "${seconds / 60} min ${seconds % 60} s" else "$seconds s"
        page.note("Audio • Up to $duration. Choose Listen for audio on the computer. Set media volume to about 25% and hold the speaker 15 cm from the microphone. Anyone nearby can record the reply.")
    }

    private val button = page.button("Play audio") {
        if (active == null) play() else stop()
    }.apply { filterTouchesWhenObscured = true }
    private val status = page.note("Keep still until the local demo accepts the reply, then stop playback.")

    fun stop() {
        if (active == null) return
        active = null
        button.setText(R.string.audio_replay)
        status.setText(R.string.audio_stopped)
    }

    private fun play() {
        val run = Any()
        active = run
        button.setText(R.string.audio_stop)
        status.setText(R.string.audio_starting)
        work.execute {
            val result = runCatching { stream(run) }
            button.post {
                if (active === run) {
                    active = null
                    button.setText(R.string.audio_replay)
                    status.setText(if (result.isSuccess) R.string.audio_finished else R.string.audio_failed)
                }
            }
        }
    }

    private fun stream(run: Any) {
        if (active !== run) return
        val rate = CompanionAudio.RATE
        val channel = AudioFormat.CHANNEL_OUT_MONO
        val format = AudioFormat.ENCODING_PCM_16BIT
        val minimum = AudioTrack.getMinBufferSize(rate, channel, format)
        check(minimum > 0)
        val track = AudioTrack.Builder()
            .setAudioAttributes(AudioAttributes.Builder().setUsage(AudioAttributes.USAGE_MEDIA)
                .setContentType(AudioAttributes.CONTENT_TYPE_MUSIC).build())
            .setAudioFormat(AudioFormat.Builder().setSampleRate(rate).setChannelMask(channel).setEncoding(format).build())
            .setTransferMode(AudioTrack.MODE_STREAM)
            .setBufferSizeInBytes(maxOf(minimum, rate * 2 / 4))
            .build()
        try {
            track.play()
            var written = 0
            for (index in 0 until audio.count) {
                if (active !== run) return
                val pcm = audio.pcm(index)
                button.post {
                    if (active === run) status.text = status.context.getString(R.string.audio_progress, index + 1, audio.count)
                }
                var offset = 0
                val deadline = SystemClock.elapsedRealtime() + 10000
                while (offset < pcm.size) {
                    if (active !== run) return
                    check(SystemClock.elapsedRealtime() < deadline)
                    val n = track.write(pcm, offset, pcm.size - offset, AudioTrack.WRITE_NON_BLOCKING)
                    check(n >= 0)
                    if (n == 0) SystemClock.sleep(15)
                    offset += n
                    written += n
                }
            }
            // Let the tail of the last packet leave the device before releasing the track.
            val deadline = SystemClock.elapsedRealtime() + 5000
            while (active === run && track.playbackHeadPosition < written) {
                check(SystemClock.elapsedRealtime() < deadline)
                SystemClock.sleep(20)
            }
        } finally {
            try {
                track.pause()
                track.flush()
            } finally {
                track.release()
            }
        }
    }
}
