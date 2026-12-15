package eth.winterlock.admin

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
    private fun reopen() = FlatSession(CompanionStore(dir, ring) {})
    @After fun cleanup() { dir.deleteRecursively() }

    @Test fun noSilentReplacementOrScanBeforeSetup() {
        assertThrows(IllegalStateException::class.java) { reopen().identity() }
        val public = reopen().openOrCreate()
        assertFalse(reopen().bound())
        assertArrayEquals(public, reopen().openOrCreate())
        assertThrows(Exception::class.java) { reopen().review("WLF1:B:bad") }
        assertTrue(File(dir, "testnet-signer.v1").delete())
        assertThrows(IllegalStateException::class.java) { reopen().openOrCreate() }
    }

    // android/lab/run.sh --test builds the desktop receiver and opts into Anvil.
    @Test(timeout = 180000) fun localSafeThroughAudio() {
        val assets = System.getenv("FLAT_LAB_ASSETS")
        assumeNotNull(assets)
        val lab = ProcessBuilder("node", "../lab/test.mjs", assets)
            .redirectError(ProcessBuilder.Redirect.INHERIT).start()
        try {
            val requests = lab.inputStream.bufferedReader()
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
            send(reopen().openOrCreate())
            var first = byteArrayOf()
            for (step in listOf("bind", "pay", "retry", "hold", "cancel")) {
                val request = checkNotNull(requests.readLine()) { "Desktop stopped at $step" }
                val approval = reopen().review(request)
                val display = approval.display
                assertEquals(step == "bind", display.binding)
                assertEquals(step == "retry", display.repeat)
                assertEquals(step == "cancel", display.cancel)
                assertEquals(when (step) {
                    "bind" -> ""
                    "hold" -> "3"
                    "cancel" -> "0"
                    else -> "1"
                }, display.amount)
                val response = reopen().approve(approval)
                assertTrue(reopen().bound())
                if (step == "pay") first = response
                if (step == "retry") assertArrayEquals(first, response)
                else assertThrows(FlatSession.StaleReview::class.java) { reopen().approve(approval) }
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
