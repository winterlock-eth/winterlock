package eth.winterlock.admin

import java.nio.ByteBuffer
import java.security.MessageDigest
import java.util.zip.CRC32
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.roundToInt
import kotlin.math.sin
import kotlin.math.sqrt

/** Local flat prototype. Send public tree material, a registration or a signed envelope.
 * The short digest groups packets for replay. The receiver must verify the reply. */
internal class CompanionAudio(bytes: ByteArray) {
    companion object {
        const val RATE = 48000
        const val MAX_BYTES = 16384
        private const val CHUNK = 128
    }

    init {
        require(bytes.size in 1..MAX_BYTES)
    }

    private val size = bytes.size
    private val id = MessageDigest.getInstance("SHA-256").digest(bytes).copyOf(6)
    private val data = (size + CHUNK - 1) / CHUNK
    private val checks = maxOf(3, (data + 4) / 5)
    val count = data + checks
    val durationMs = 540 + count * 3380 + 360
    private val chunks = Array(count) { ByteArray(CHUNK) }

    init {
        // Outer code across packets. Zero padding is part of the last data chunk for parity.
        for (i in 0 until data) bytes.copyInto(chunks[i], 0, i * CHUNK, minOf(size, (i + 1) * CHUNK))
        val outer = ReedSolomon(checks)
        for (j in 0 until CHUNK) {
            val word = outer.encode(ByteArray(data) { chunks[it][j] })
            for (i in data until count) chunks[i][j] = word[i]
        }
    }

    fun packet(index: Int): ByteArray {
        val frame = ByteBuffer.allocate(144)
        frame.put(87).put(76).put(2).put(index.toByte()).putShort(size.toShort()).put(id)
        // Vary repeated bytes and padding so long runs don't concentrate in the same tones.
        var x = 0x574c0000 or index
        for (b in chunks[index]) {
            x = x xor (x shl 13)
            x = x xor (x ushr 17)
            x = x xor (x shl 5)
            frame.put((b.toInt() xor x).toByte())
        }
        val crc = CRC32().apply { update(frame.array(), 0, frame.position()) }
        frame.putInt(crc.value.toInt())
        return inner.encode(frame.array())
    }

    private val inner = ReedSolomon(60)

    /** One packet at a time to bound memory even for a multi-minute pairing answer. */
    fun pcm(index: Int): ShortArray = Six.modulate(packet(index), index == 0, index == count - 1)
}

/** Systematic RS over GF(256), roots alpha^0 through alpha^(checks - 1). */
private class ReedSolomon(private val checks: Int) {
    private val exp = IntArray(510)
    private val log = IntArray(256)
    private val generator = IntArray(checks + 1)

    init {
        var x = 1
        for (i in 0 until 255) {
            exp[i] = x
            exp[i + 255] = x
            log[x] = i
            x = x shl 1
            if (x >= 256) x = x xor 0x11d
        }
        generator[0] = 1
        for (i in 0 until checks) {
            for (j in i + 1 downTo 1) generator[j] = generator[j] xor mul(generator[j - 1], exp[i])
        }
    }

    private fun mul(a: Int, b: Int) = if (a == 0 || b == 0) 0 else exp[log[a] + log[b]]

    fun encode(data: ByteArray): ByteArray {
        val word = data.copyOf(data.size + checks)
        for (i in data.indices) {
            val a = word[i].toInt() and 255
            for (j in 1..checks) word[i + j] = (word[i + j].toInt() xor mul(a, generator[j])).toByte()
        }
        data.copyInto(word)
        return word
    }
}

/** Six parallel 4-FSK groups carry three bytes every two 24 ms symbols. */
private object Six {
    private const val MS = CompanionAudio.RATE / 1000
    private const val TAU = 2 * PI
    private const val SPAN = 24 * MS
    private const val SYNC = 60 * MS

    private fun fade(i: Int, n: Int, edge: Double): Double {
        val f = sin(PI / 2 * minOf(1.0, i / edge, (n - 1 - i) / edge))
        return f * f
    }

    private fun sample(v: Float) = (v * 32767.0).roundToInt().toShort()

    // Descending sweep, 1650 Hz marker, then 16 ms of silence.
    private val intro = ShortArray(100 * MS).apply {
        for (i in 0 until SYNC) {
            val phase = TAU * i / CompanionAudio.RATE * (2875 - 937.5 * i / SYNC)
            val sweep = (sin(phase) * fade(i, SYNC, 3.0 * MS)).toFloat()
            this[i] = sample((0.24 * sweep).toFloat())
        }
        for (i in 0 until SPAN) {
            val phase = TAU * 1650 * i / CompanionAudio.RATE
            this[SYNC + i] = sample((0.24 * sin(phase) * fade(i, SPAN, 2.0 * MS)).toFloat())
        }
    }
    private val tones = Array(24) { bin ->
        FloatArray(SPAN) { i ->
            val phase = TAU * ((13 + bin) * 80.0 * i / CompanionAudio.RATE + bin * bin / 48.0)
            (cos(phase) * fade(i, SPAN, 0.65 * MS)).toFloat()
        }
    }

    fun modulate(word: ByteArray, first: Boolean, last: Boolean): ShortArray {
        val lead = if (first) 540 * MS else 0
        val trail = if (last) 360 * MS else 0
        val rows = word.size * 4 / 6
        val out = ShortArray(lead + intro.size + rows * SPAN + 16 * MS + trail)
        intro.copyInto(out, lead)
        val mix = FloatArray(SPAN)
        var pos = lead + intro.size
        for (row in 0 until rows) {
            mix.fill(0f)
            for (group in 0 until 6) {
                val pair = row * 6 + group
                val symbol = (word[pair / 4].toInt() ushr (2 * (pair % 4))) and 3
                val tone = tones[group * 4 + symbol]
                for (i in mix.indices) mix[i] += tone[i]
            }
            val scale = minOf(0.29 / sqrt(1.5), 0.87 / mix.maxOf { abs(it) })
            for (v in mix) out[pos++] = sample((v * scale).toFloat())
        }
        return out
    }
}
