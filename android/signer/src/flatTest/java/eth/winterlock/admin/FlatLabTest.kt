package eth.winterlock.admin

import com.google.zxing.common.BitMatrix
import com.google.zxing.qrcode.decoder.Decoder
import eth.winterlock.admin.core.seedOfWords
import eth.winterlock.admin.core.wordsOfSeed
import java.io.DataOutputStream
import java.io.File
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.file.Files
import java.util.concurrent.TimeUnit
import org.junit.After
import org.junit.Assert.*
import org.junit.Assume.assumeNotNull
import org.junit.Test

class FlatLabTest {
    private val dir = Files.createTempDirectory("flat-lab").toFile()
    private val ring = TestRing()
    private val managerRing = TestRing()
    private val managerDir = File(dir, "manager").apply { mkdir() }
    private val seed = ByteArray(16).apply { java.security.SecureRandom().nextBytes(this) }
    private fun reopen() = FlatSession(CompanionStore(dir, ring) {}, CompanionStore(managerDir, managerRing) {})
    @After fun cleanup() { dir.deleteRecursively() }

    @Test fun noSilentReplacementOrScanBeforeSetup() {
        assertFalse(reopen().hasManager())
        assertThrows(Exception::class.java) { reopen().review("WLF1:B:bad") }
        val public = reopen().create(seed, true)
        assertFalse(reopen().paired())
        assertTrue(reopen().hasManager())
        assertTrue(reopen().cold())
        assertArrayEquals(public, reopen().open(seedOfWords(wordsOfSeed(seed).joinToString(" "))))
        assertThrows(IllegalStateException::class.java) { reopen().open(ByteArray(16)) }
        assertThrows(IllegalStateException::class.java) { reopen().create(seed, false) }
        assertTrue(File(dir, "testnet-signer.v1").delete())
        assertThrows(IllegalStateException::class.java) { reopen().open(seed) }
        assertThrows(IllegalStateException::class.java) { reopen().create(seed, true) }
    }

    @Test fun managerOnlyNeverCreatesAPhonePaymentKey() {
        val public = reopen().create(seed, false)
        assertEquals(0x48, public[0].toInt())
        assertArrayEquals(ByteArray(32), public.copyOfRange(33, 65))
        assertTrue(ring.aliases().isEmpty())
        assertFalse(reopen().cold())
        assertFalse(reopen().paired())
        assertTrue(File(managerDir, "testnet-signer.v1").delete())
        assertTrue(reopen().hasManager())
        assertThrows(IllegalStateException::class.java) { reopen().create(seed, false) }
    }

    // The 0x55 manager and fresh member of android/rust/src/flat_manager_tests.rs.
    private fun word(hex: String) = hex.padStart(64, '0')
    private val pairRequest = "WLF2:P:H:4642e6158201ec0ec52e4df2b6ea5528d9d0390859f7dd6181aa5561543ba7f5:" +
        word("7a69") + word("10657a3bc2b50d4ee4513d0aab6bb834b60e5054") +
        "39f51c9c3ca10a2cc3e4918c9ecfba08809d084cbb0f55edfaa630c997354666" + word("") +
        "44737eeded50d40c55dc2e3e2617b2548130935d8ef3c62d4d5250a5e85e8364:" + "bb".repeat(20) + ":" + "cc".repeat(32)

    @Test fun pairingSignsThePhoneDeadlineAndRetriesItExactly() {
        val manager = ByteArray(16) { 0x55 }
        reopen().create(manager, false)
        val before = System.currentTimeMillis() / 1000
        val pairing = reopen().pairing(pairRequest)
        val after = System.currentTimeMillis() / 1000
        assertFalse(pairing.repeat)
        assertTrue(pairing.display.deadline.toLong() in before + 3600..after + 3600)
        val reply = reopen().pair(pairing, manager)
        assertEquals(9328, reply.size)
        assertEquals(pairing.display.deadline.toLong(), ByteBuffer.wrap(reply, 9320, 8).long)
        assertTrue(reopen().paired())
        // Later and after a restart, a retry replays the recorded deadline, not the clock.
        val retry = reopen().pairing(pairRequest)
        assertTrue(retry.repeat)
        assertEquals(pairing.display.deadline, retry.display.deadline)
        assertArrayEquals(pairing.display.records, retry.display.records)
        assertArrayEquals(reply, reopen().pair(retry, manager))
    }

    @Test fun pairingRefusesAReviewThatOutlivedItsDeadline() {
        val manager = ByteArray(16) { 0x55 }
        reopen().create(manager, false)
        val pairing = reopen().pairing(pairRequest)
        val old = FlatSession.Pairing(pairing.display.copy(deadline = 4000UL), false, pairRequest, pairing.stateHash)
        assertThrows(FlatSession.ExpiredReview::class.java) { reopen().pair(old, manager) }
        assertFalse(reopen().paired())
        assertEquals(9328, reopen().pair(pairing, manager).size)
    }

    @Test(timeout = 180000) fun bothKeysOnPhone() = runLab(true)
    @Test(timeout = 180000) fun managerOnPhoneBrowserPays() = runLab(false)

    // android/lab/run.sh --test builds the desktop receiver and opts into Anvil.
    private fun runLab(cold: Boolean) {
        val assets = System.getenv("FLAT_LAB_ASSETS")
        assumeNotNull(assets)
        val extension = System.getenv("FLAT_LAB_EXTENSION") == "1"
        val script = if (extension) "../../app/scripts/flat-android.mjs" else "../lab/test.mjs"
        val lab = ProcessBuilder("node", script, assets, if (cold) "cold" else "hot")
            .redirectError(ProcessBuilder.Redirect.INHERIT).start()
        try {
            val requests = lab.inputStream.bufferedReader()
            // The extension test sends the module grid from the actual rendered SVG.
            // Decode it here with the same QR library as the phone.
            fun scan(): String {
                val line = checkNotNull(requests.readLine()) { "Desktop stopped before QR" }
                if (!extension) return line
                val side = kotlin.math.sqrt(line.length.toDouble()).toInt()
                require(side * side == line.length && side in 21..177)
                val grid = BitMatrix(side)
                line.forEachIndexed { index, bit -> if (bit == '1') grid.set(index % side, index / side) }
                return Decoder().decode(grid).text
            }
            val out = DataOutputStream(lab.outputStream.buffered())
            fun send(bytes: ByteArray) {
                val audio = CompanionAudio(bytes)
                out.writeInt(bytes.size)
                out.write(bytes)
                out.writeInt(audio.count)
                repeat(audio.count) { i ->
                    val samples = audio.pcm(i)
                    val block = ByteBuffer.allocate(samples.size * 2).order(ByteOrder.LITTLE_ENDIAN)
                    block.asShortBuffer().put(samples)
                    out.writeInt(block.capacity())
                    out.write(block.array())
                }
                out.flush()
            }
            val setup = reopen().create(seed, cold)
            send(setup)
            val registration = checkNotNull(requests.readLine())
            val requestText = scan()
            val pairing = reopen().pairing(requestText)
            assertFalse(pairing.repeat)
            assertEquals(cold, pairing.display.cold)
            assertEquals("0x$registration", pairing.display.registration)
            val opposite = requestText.replaceFirst(if (cold) ":C:" else ":H:", if (cold) ":H:" else ":C:")
            assertThrows(Exception::class.java) { reopen().pairing(opposite) }
            assertThrows(IllegalStateException::class.java) { reopen().pair(pairing, ByteArray(16)) }
            assertFalse(reopen().paired())
            val reply = reopen().pair(pairing, seed)
            assertEquals(9328, reply.size)
            assertEquals(pairing.display.deadline.toLong(), ByteBuffer.wrap(reply, 9320, 8).long)
            assertTrue(reopen().paired())
            assertThrows(FlatSession.StaleReview::class.java) { reopen().pair(pairing, seed) }
            val retry = reopen().pairing(requestText)
            assertTrue(retry.repeat)
            assertArrayEquals(reply, reopen().pair(retry, seed))
            val modified = requestText.dropLast(1) + if (requestText.last() == 'A') "B" else "A"
            assertThrows(Exception::class.java) { reopen().pairing(modified) }
            assertArrayEquals(setup, reopen().open(seed))
            // Valid audio framing with a damaged grant must fail before deployment.
            // Its last byte comes before the 8-byte deadline.
            if (extension) send(reply.copyOf().apply { this[9319] = (this[9319].toInt() xor 1).toByte() })
            send(reply)
            if (!cold) {
                assertTrue(ring.aliases().isEmpty())
                assertThrows(IllegalStateException::class.java) { reopen().review("WLF1:T:") }
            }
            var first = byteArrayOf()
            if (cold) for (step in listOf("pay", "retry", "hold", "cancel")) {
                val request = scan()
                val approval = reopen().review(request)
                val display = approval.display
                assertFalse(display.binding)
                assertEquals(pairing.display.registration, display.fingerprint)
                assertEquals(step == "retry", display.repeat)
                assertEquals(step == "cancel", display.cancel)
                assertEquals(when (step) {
                    "hold" -> "3"
                    "cancel" -> "0"
                    else -> "1"
                }, display.amount)
                val response = reopen().approve(approval)
                if (step == "pay") first = response
                if (step == "retry") assertArrayEquals(first, response)
                else assertThrows(FlatSession.StaleReview::class.java) { reopen().approve(approval) }
                if (extension && step == "hold") {
                    send(response.copyOf().apply { this[lastIndex] = (last().toInt() xor 1).toByte() })
                }
                send(response)
            }
            assertEquals("done", requests.readLine())
            assertTrue(lab.waitFor(10, TimeUnit.SECONDS))
            assertEquals(0, lab.exitValue())
        } finally {
            lab.destroy()
        }
    }
}
