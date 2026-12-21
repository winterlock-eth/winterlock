package eth.winterlock.admin

import eth.winterlock.admin.core.InputException
import eth.winterlock.admin.core.Manager
import java.io.File
import java.nio.ByteBuffer
import java.nio.file.Files
import org.junit.Assert.*
import org.junit.Test

/** The real native wallet over the real sealed store. Only the Keystore is replaced. */
class WalletSessionTest {
    private val dir = Files.createTempDirectory("wallet").toFile()
    private val ring = TestRing()
    private var time = 1_800_000_000L
    private val session get() = WalletSession(CompanionStore(dir, ring) {}) { time * 1000 }
    private fun <T> words(use: (Manager) -> T) = Manager(ByteArray(32) { 7 }).use(use)

    /** A payment key on this phone for the shared Safe [scope]. */
    private fun grant(scope: Int): ByteArray {
        val genesis = session.setupCode().copyOfRange(4, 36)
        return ByteBuffer.allocate(512).run {
            put("WLQ1".toByteArray()).put(1).putLong(11_155_111).put(genesis)
            put(ByteArray(32) { 1 }).put(ByteArray(32) { 2 }).put(1).put(genesis)
            put(0).put(1).putLong(1).putLong(2) // phone holder, leanSPHINCS-f, the first shared row
            put(ByteArray(48)).put(0).put(ByteArray(32)).put(ByteArray(20) { scope.toByte() }).put(8)
            putLong(time + 3600)
            array().copyOf(position())
        }
    }

    @Test
    fun approvesOnceRecordedAndRepeatsTheSameReply() {
        assertFalse(session.exists())
        words { session.create(it) }
        assertTrue(session.exists())
        assertThrows(IllegalStateException::class.java) { words { session.create(it) } }

        val review = session.review(grant(5))
        assertEquals("Sign for a shared Safe", review.display.title)
        assertTrue(review.display.needsWords)
        val reply = words { session.approve(review, it) }
        assertEquals("WLA1", String(reply.copyOf(4)))
        // The reply was lost. The same request, reviewed again, gives the same bytes.
        assertArrayEquals(reply, words { session.approve(session.review(review.request), it) })
        // The first review no longer matches what the phone holds.
        assertThrows(WalletSession.StaleReview::class.java) { words { session.approve(review, it) } }
    }

    @Test
    fun wrongWordsAndLateApprovalsChangeNothing() {
        words { session.create(it) }
        val file = File(dir, "testnet-signer.v1")
        val before = file.readBytes()
        val review = session.review(grant(5))
        // The same bytes as 12 words are another wallet.
        Manager(ByteArray(16) { 7 }).use { other ->
            assertThrows(WalletSession.WrongWords::class.java) { session.approve(review, other) }
        }
        assertThrows(IllegalStateException::class.java) { session.approve(review, null) }
        time += 3601
        assertThrows(InputException::class.java) { words { session.approve(review, it) } }
        assertArrayEquals(before, file.readBytes())
        time -= 3601
        assertThrows(InputException::class.java) { session.review(review.request.copyOf(100)) }
        // A restored older file never opens after an approval.
        words { session.approve(review, it) }
        file.writeBytes(before)
        assertThrows(IllegalStateException::class.java) { session.setupCode() }
    }
}
