package eth.winterlock.admin

import java.io.File
import java.nio.file.Files
import javax.crypto.KeyGenerator
import javax.crypto.SecretKey
import org.junit.Assert.*
import org.junit.Test

/** Only the Keystore is replaced. AES-GCM, write ordering, retirement and reopen run as on phone. */
internal class TestRing : SealingKeys {
    private val keys = mutableMapOf<String, SecretKey>()
    var refuseDelete = false
    override fun aliases() = keys.keys.toSet()
    override fun create(alias: String) = KeyGenerator.getInstance("AES").generateKey().also { keys[alias] = it }
    override fun load(alias: String) = keys.getValue(alias)
    override fun delete(alias: String) {
        check(!refuseDelete)
        keys.remove(alias)
    }
}

class CompanionStoreTest {
    private val first = ByteArray(72) { 37 }
    private val next = ByteArray(80) { 56 }
    private val dir = Files.createTempDirectory("companion").toFile()
    private val file = File(dir, "testnet-signer.v1")
    private val ring = TestRing()
    private var synced = 0

    private fun reopen() = CompanionStore(dir, ring) { synced++ }
    private fun setup() {
        reopen().openOrCreate({ first.copyOf() }) { assertArrayEquals(first, it) }
        assertFalse(file.readBytes().contentEquals(first))
        assertEquals(1, ring.aliases().size)
    }

    @Test
    fun retiresOldKeyAndRejectsAnOlderFileAfterSigning() {
        setup()
        val key = ring.aliases()
        val old = file.readBytes()
        val called = reopen().approve({
            assertArrayEquals(first, it)
            next.copyOf()
        }) {
            assertArrayEquals(next, it)
            assertNotEquals(key, ring.aliases())
            assertEquals(1, ring.aliases().size)
            assertTrue(synced >= 5)
            true
        }
        assertTrue(called)
        reopen().readOnly { assertArrayEquals(next, it) }
        file.writeBytes(old)
        assertThrows(IllegalStateException::class.java) { reopen().readOnly { fail() } }
        assertThrows(IllegalStateException::class.java) { reopen().openOrCreate({ error("never regenerate") }) { fail() } }
        assertEquals(1, ring.aliases().size)
    }

    @Test
    fun deletionTamperingAndAStaleApprovalNeverSign() {
        setup()
        val old = file.readBytes()
        assertThrows(IllegalStateException::class.java) { reopen().approve({ error("stale") }) { fail() } }
        assertArrayEquals(old, file.readBytes())
        old[old.lastIndex] = (old.last().toInt() xor 1).toByte()
        file.writeBytes(old)
        assertThrows(javax.crypto.AEADBadTagException::class.java) { reopen().approve({ next }) { fail() } }
        assertTrue(file.delete())
        var created = false
        assertThrows(IllegalStateException::class.java) {
            reopen().openOrCreate({ created = true; first.copyOf() }) { fail() }
        }
        assertFalse(created)
    }

    @Test
    fun crashAfterRenameRecoversTheAuthenticatedReservationBeforeSigning() {
        setup()
        var writes = 0
        val stop = CompanionStore(dir, ring) { if (++writes == 2) error("interrupted directory sync") }
        assertThrows(IllegalStateException::class.java) { stop.approve({ next.copyOf() }) { fail() } }
        assertEquals(2, ring.aliases().size)
        reopen().readOnly { assertArrayEquals(next, it) }
        assertEquals(1, ring.aliases().size)
        val alias = ring.aliases()
        reopen().approve({ it.copyOf() }) { assertArrayEquals(next, it) }
        assertEquals(alias, ring.aliases())
    }

    @Test
    fun refusedRetirementAndAbandonedWriteFailClosed() {
        setup()
        File(dir, "testnet-signer.new").writeBytes(byteArrayOf(1))
        ring.create("abandoned")
        ring.refuseDelete = true
        assertThrows(IllegalStateException::class.java) { reopen().approve({ next }) { fail() } }
        ring.refuseDelete = false
        reopen().readOnly { assertArrayEquals(first, it) }
        assertEquals(1, ring.aliases().size)
        ring.refuseDelete = true
        assertThrows(IllegalStateException::class.java) { reopen().approve({ next.copyOf() }) { fail() } }
        assertEquals(2, ring.aliases().size)
        ring.refuseDelete = false
        reopen().readOnly { assertArrayEquals(next, it) }
    }
}
