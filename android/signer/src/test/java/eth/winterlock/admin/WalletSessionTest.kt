package eth.winterlock.admin

import eth.winterlock.admin.core.InputException
import eth.winterlock.admin.core.Manager
import eth.winterlock.admin.core.NextWords
import eth.winterlock.admin.core.walletNetworks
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

    /** A payment key of the type [profile] on this phone for the shared Safe [scope]. */
    private fun grant(scope: Int, profile: Int = 1): ByteArray {
        val genesis = session.setupCode().copyOfRange(4, 36)
        return ByteBuffer.allocate(512).run {
            put("WLQ1".toByteArray()).put(1).putLong(11_155_111).put(genesis)
            put(ByteArray(32) { 1 }).put(ByteArray(32) { 2 }).put(1).put(genesis)
            put(0).put(profile.toByte()).putLong(1).putLong(2) // phone holder, key type, the first shared row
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
        assertFalse(review.display.ownPaymentKey)
        val reply = words { session.approve(review, it) }
        assertEquals("WLA1", String(reply.copyOf(4)))
        // The reply was lost. The same request, reviewed again, gives the same bytes.
        assertArrayEquals(reply, words { session.approve(session.review(review.request), it) })
        // The first review no longer matches what the phone holds.
        assertThrows(WalletSession.StaleReview::class.java) { words { session.approve(review, it) } }
    }

    @Test
    fun aKeyOfTheNewTypeSignsFromTheSealedStore() {
        words { session.create(it) }
        val review = session.review(grant(5, profile = 4))
        assertEquals("Sign for a shared Safe", review.display.title)
        val reply = words { session.approve(review, it) }
        // The key's material, the manager's proof, and the new key's own: its public key and signature.
        assertEquals(4 + 1 + 32 + 32 + 4660 + 6812, reply.size)
        assertArrayEquals(reply, words { session.approve(session.review(review.request), it) })
        // The other type for the same Safe is another key, and both stay in the store.
        val first = words { session.approve(session.review(grant(5)), it) }
        assertEquals(4 + 1 + 32 + 32 + 2 * 4660, first.size)
        assertFalse(reply.copyOfRange(37, 69).contentEquals(first.copyOfRange(37, 69)))
        assertArrayEquals(reply, words { session.approve(session.review(review.request), it) })
    }

    @Test
    fun wrongWordsAndLateApprovalsChangeNothing() {
        words { session.create(it) }
        val file = File(dir, "testnet-signer.v1")
        val before = file.readBytes()
        val review = session.review(grant(5))
        // The same bytes as 12 words are another wallet.
        Manager(ByteArray(16) { 7 }).use { other ->
            assertThrows(InputException::class.java) { session.approve(review, other) }
        }
        assertThrows(InputException::class.java) { session.approve(review, null) }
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

    /** A management request for the wallet of [genesis], signed by [signer], around [body]. */
    private fun manage(kind: Int, genesis: ByteArray, signer: ByteArray, chain: Long = 11_155_111, body: ByteBuffer.() -> Unit): ByteArray =
        ByteBuffer.allocate(512).run {
            put("WLQ1".toByteArray()).put(kind.toByte()).putLong(chain).put(genesis)
            put(ByteArray(32) { 1 }).put(ByteArray(32) { 2 }).put(1).put(signer)
            body()
            putLong(time + 3600)
            array().copyOf(position())
        }

    @Test
    fun newWordsNeedTheOldOnesAsWell() {
        words { session.create(it) }
        val genesis = session.setupCode().copyOfRange(4, 36)
        // The manager's group after its first write, and leanSPHINCS-f for the next key. Then the empty
        // group of the words' own payment key, which changes with them, and the Safe it pays from.
        val safe = session.about().safe!!.drop(2).chunked(2).map { it.toInt(16).toByte() }.toByteArray()
        val rotate = manage(3, genesis, genesis) {
            put(ByteArray(32) { 3 }).putLong(0).putLong(1).put(1).put(ByteArray(48)).put(safe)
        }
        val review = session.review(rotate)
        assertEquals("Change the recovery words", review.display.title)
        assertEquals(NextWords.MAKE, review.display.nextWords)
        assertThrows(InputException::class.java) { words { session.approve(review, it) } }
        Manager(ByteArray(16) { 7 }).use { next ->
            val reply = words { session.approve(review, it, next) }
            // The new key, the old words' grant and the new words' proof of possession, then the new
            // words' payment key, their grant for it and its own proof.
            assertEquals(4 + 1 + 32 + 32 + 2 * 4660 + 32 + 4660 + 6812, reply.size)
            val again = session.review(rotate)
            assertEquals(NextWords.TYPE, again.display.nextWords)
            assertArrayEquals(reply, words { session.approve(again, it, next) })
            // The app keeps both keys for the next network, and uses them only where the old one signs.
            assertTrue(words { session.signs(it, again) })
            assertFalse(session.signs(next, again))
            // Other words that someone types are refused. Ones that the app just made aren't.
            Manager(ByteArray(32) { 9 }).use { other ->
                assertThrows(InputException::class.java) { words { session.approve(again, it, other) } }
            }
            // The wallet keeps its address, and both sets of words are its own.
            assertArrayEquals(genesis, session.setupCode().copyOfRange(4, 36))
            assertEquals("0x" + reply.copyOfRange(37, 69).joinToString("") { "%02x".format(it) }, session.about().key)
            Manager.made(ByteArray(32) { 9 }).use { other ->
                val replaced = words { session.approve(again, it, other) }
                assertEquals("0x" + replaced.copyOfRange(37, 69).joinToString("") { "%02x".format(it) }, session.about().key)
            }
        }
    }

    @Test
    fun aChangeKeepsItsKeysForTheOtherNetworksOnly() {
        words { session.create(it) }
        val genesis = session.setupCode().copyOfRange(4, 36)
        val safe = session.about().safe!!.drop(2).chunked(2).map { it.toInt(16).toByte() }.toByteArray()
        fun request(chain: Long, signer: ByteArray = genesis) = manage(3, genesis, signer, chain) {
            put(ByteArray(32) { 3 }).putLong(0).putLong(1).put(1).put(ByteArray(48)).put(safe)
        }
        var clock = 0L
        fun change() = WordChange(Manager(ByteArray(32) { 7 }), Manager(ByteArray(16) { 7 }), walletNetworks().toSet()) { clock }
        val networks = listOf(11_155_111L, 421_614L, 84_532L)
        assertEquals(networks.map { it.toULong() }, walletNetworks())

        // Each network is reviewed and approved, and the last one ends it.
        val all = change()
        val next = networks.map { chain ->
            val review = session.review(request(chain))
            assertTrue(all.serves(session, review))
            all.approve(session, review).copyOfRange(37, 69).toList()
        }
        assertEquals("every network moves to the same key", 1, next.toSet().size)
        assertEquals(0L, all.left)
        assertFalse(all.serves(session, session.review(request(84_532))))
        all.close()

        // Approving one network twice, as after a lost reply, doesn't end it. Its time does, counted
        // from the start. A request that the new words sign isn't part of it.
        val some = change()
        repeat(3) { some.approve(session, session.review(request(421_614))) }
        assertEquals(600_000L, some.left)
        assertFalse(some.serves(session, session.review(request(421_614, next[0].toByteArray()))))
        clock = 599_999
        some.approve(session, session.review(request(84_532)))
        assertEquals(1L, some.left)
        clock = 600_000
        assertEquals(0L, some.left)
        assertFalse(some.serves(session, session.review(request(11_155_111))))
        some.close()
        val late = session.review(request(11_155_111))
        assertThrows(IllegalStateException::class.java) { some.approve(session, late) }
    }

    /** The screen closes the keys while the worker signs, as when the app is left or their time ends. */
    @Test
    fun keysClosedDuringASignatureAreWipedAfterIt() {
        words { session.create(it) }
        val review = session.review(grant(5))
        val key = Manager(ByteArray(32) { 7 })
        val kept = WordKeys(key)
        val reply = kept.use { (signer) ->
            kept.close()
            assertTrue(kept.closed)
            session.approve(review, signer)
        }
        assertArrayEquals(reply, words { session.approve(session.review(review.request), it) })
        assertThrows(IllegalStateException::class.java) { kept.use { fail() } }
        assertThrows("the core's object is gone too", IllegalStateException::class.java) { session.signs(key, review) }
        kept.close()
    }

    @Test
    fun aGuardianSignsWithItsStoredKey() {
        session.createGuardian()
        val code = session.setupCode()
        assertEquals("WLG1", String(code.copyOf(4)))
        assertTrue(session.about().guardian)
        assertNull(session.about().safe)
        assertThrows(IllegalStateException::class.java) { words { session.create(it) } }
        val wallet = ByteArray(32) { 9 }
        // The empty guardian group, and this phone's key as the leanSPHINCS-f guardian.
        val enrol = manage(5, wallet, wallet) { put(ByteArray(48)).put(1).put(code, 4, 32) }
        val review = session.review(enrol)
        assertEquals("Guard a wallet", review.display.title)
        assertFalse(review.display.needsWords)
        assertTrue(review.display.confirmTwice)
        assertEquals(4 + 1 + 32 + 4660, session.approve(review, null).size)
        assertNotNull(session.about().safe)
        // It guards that wallet only.
        val other = ByteArray(32) { 8 }
        assertThrows(InputException::class.java) {
            session.review(manage(5, other, other) { put(ByteArray(48)).put(1).put(code, 4, 32) })
        }
    }
}
