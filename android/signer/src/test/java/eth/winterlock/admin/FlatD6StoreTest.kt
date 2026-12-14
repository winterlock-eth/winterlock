package eth.winterlock.admin

import java.io.File
import java.io.RandomAccessFile
import java.nio.channels.FileChannel
import java.nio.file.Files
import java.util.concurrent.TimeUnit
import javax.crypto.KeyGenerator
import javax.crypto.spec.SecretKeySpec
import org.junit.After
import org.junit.Assert.*
import org.junit.Test

// The host fixture signs only fixed transactions with public test secrets.
// Only the real CompanionStore sees its own ciphertext and sealing keys.
private class Refused(reason: String) : IllegalStateException(reason)

private fun fixture(device: String, step: String, tx: String = "", journal: ByteArray = byteArrayOf()): ByteArray {
    val child = ProcessBuilder(System.getProperty("flatD6Fixture"), device, step, tx).start()
    try {
        child.outputStream.use { it.write(journal) }
        check(child.waitFor(15, TimeUnit.SECONDS)) { "D6 test helper timed out" }
        val error = child.errorStream.bufferedReader().readText().trim()
        if (child.exitValue() == 2) throw Refused(error)
        check(child.exitValue() == 0) { error }
        return child.inputStream.readBytes()
    } finally {
        child.destroyForcibly()
    }
}

private fun CompanionStore.vote(tx: String, device: String = "original"): ByteArray = approve(
    { fixture(device, "reserve", tx, it) },
    { fixture(device, "sign", tx, it) },
)

// Two actual JVMs need the same disposable sealing keys. Only this test
// substitutes regular files for the Android Keystore.
private class TestFileRing(dir: File) : SealingKeys {
    private val keys = File(dir, "keys").apply { mkdirs() }
    override fun aliases() = keys.list()!!.toSet()
    override fun create(alias: String) = KeyGenerator.getInstance("AES").generateKey().also {
        File(keys, alias).writeBytes(it.encoded)
    }
    override fun load(alias: String) = SecretKeySpec(File(keys, alias).readBytes(), "AES")
    override fun delete(alias: String) { check(File(keys, alias).delete()) }
}

private fun open(dir: File, afterSync: () -> Unit = {}) = CompanionStore(dir, TestFileRing(dir)) {
    FileChannel.open(it.toPath()).use { channel -> channel.force(true) }
    afterSync()
}

private fun provision(dir: File, device: String = "original") {
    open(dir).openOrCreate({ fixture(device, "setup") }) { assertArrayEquals(fixture(device, "setup"), it) }
}

// Separate JVMs have distinct Java monitors. Only the OS lock and the files
// survive process boundaries. Killing this child cannot run JVM cleanup.
object D6Child {
    @JvmStatic
    fun main(args: Array<String>) {
        val dir = File(args[0])
        if (args[1] == "interrupt") {
            open(dir).approve({ fixture("original", "reserve", "pay-a", it) }) {
                // Both readbacks and alias retirement have finished under the lock.
                Runtime.getRuntime().halt(42)
            }
            error("unexpected return")
        }
        check(args[1] == "compete")
        RandomAccessFile(File(dir, "testnet-signer.lock"), "rw").use {
            check(it.channel.tryLock() == null)
        }
        check(File(dir, "competing").createNewFile())
        try {
            open(dir).vote("pay-b")
            error("a second payment signed")
        } catch (e: Refused) {
            check(e.message == "second leaf reserved for cancellation")
        }
    }
}

class FlatD6StoreTest {
    private val dir = Files.createTempDirectory("d6-phone").toFile()
    private val file = File(dir, "testnet-signer.v1")

    @After
    fun cleanup() { dir.deleteRecursively() }

    @Test
    fun interruptionAfterRenameAndBeforeExportOnlyPermitsTheSameDigestOrCancellation() {
        provision(dir)
        val old = file.readBytes()
        var syncs = 0
        val stop = open(dir) { if (++syncs == 2) error("interrupted directory sync") }
        var released = false
        assertThrows(IllegalStateException::class.java) {
            stop.approve({ fixture("original", "reserve", "pay-a", it) }) { released = true }
        }
        assertFalse(released)
        assertEquals(2, TestFileRing(dir).aliases().size)
        assertThrows(Refused::class.java) { open(dir).vote("pay-b") }
        val first = open(dir).vote("pay-a")
        assertEquals(1704, first.size)
        assertEquals(0, first[63].toInt())
        assertArrayEquals(first, open(dir).vote("pay-a"))
        val cancel = open(dir).vote("cancel")
        assertEquals(1, cancel[63].toInt())
        assertArrayEquals(cancel, open(dir).vote("cancel"))
        assertThrows(Refused::class.java) { open(dir).vote("pay-b") }

        file.writeBytes(old)
        val rollback = assertThrows(IllegalStateException::class.java) { open(dir).vote("pay-b") }
        assertTrue(rollback.message.orEmpty().contains("retired companion key"))
    }

    @Test
    fun lossRequiresFreshSetupAndRejectsAnOutstandingOldRequest() {
        provision(dir)
        open(dir).readOnly { bytes ->
            assertThrows(Refused::class.java) { fixture("original", "sign", "pay-a", bytes) }
        }
        val original = open(dir).vote("pay-a")
        assertTrue(file.delete())
        val loss = assertThrows(IllegalStateException::class.java) { open(dir).vote("pay-b") }
        assertTrue(loss.message.orEmpty().contains("Missing or damaged companion state"))
        val setup = assertThrows(IllegalStateException::class.java) { provision(dir) }
        assertTrue(setup.message.orEmpty().contains("companion state is missing"))

        val fresh = File(dir, "replacement").apply { mkdir() }
        provision(fresh, "replacement")
        assertThrows(Refused::class.java) { open(fresh).vote("pay-a", "original") }
        val next = open(fresh).vote("pay-a", "replacement")
        // D6 opening includes the root and public seed.
        assertFalse(original.copyOfRange(416, 480).contentEquals(next.copyOfRange(416, 480)))
    }

    private fun startChild(mode: String): Process {
        val classpath = listOf(D6Child::class.java, CompanionStore::class.java, Unit::class.java)
            .map { File(checkNotNull(it.protectionDomain).codeSource.location.toURI()) }.distinct().joinToString(File.pathSeparator)
        return ProcessBuilder(
            File(System.getProperty("java.home"), "bin/java").path, "-cp", classpath,
            "-DflatD6Fixture=" + System.getProperty("flatD6Fixture"), D6Child::class.java.name, dir.path, mode,
        ).redirectErrorStream(true).start()
    }

    @Test
    fun deathAfterCommitBeforeSigningDoesNotFreeTheLeaf() {
        provision(dir)
        val child = startChild("interrupt")
        try {
            assertTrue(child.waitFor(20, TimeUnit.SECONDS))
            assertEquals(child.inputStream.bufferedReader().readText(), 42, child.exitValue())
            assertEquals(1, TestFileRing(dir).aliases().size)
            assertThrows(Refused::class.java) { open(dir).vote("pay-b") }
            assertEquals(0, open(dir).vote("pay-a")[63].toInt())
            assertEquals(1, open(dir).vote("cancel")[63].toInt())
        } finally {
            child.destroyForcibly()
        }
    }

    @Test
    fun separateSignerProcessesCompeteForOnePaymentLeaf() {
        provision(dir)
        var child: Process? = null
        try {
            val first = open(dir).approve({ before ->
                val updated = fixture("original", "reserve", "pay-a", before)
                val signer = startChild("compete").also { child = it }
                val end = System.nanoTime() + TimeUnit.SECONDS.toNanos(15)
                while (!File(dir, "competing").exists()) {
                    if (!signer.isAlive) error(signer.inputStream.bufferedReader().readText())
                    check(System.nanoTime() < end) { "second signer failed to start" }
                    Thread.sleep(10)
                }
                updated
            }, { fixture("original", "sign", "pay-a", it) })
            val signer = checkNotNull(child)
            assertTrue(signer.waitFor(20, TimeUnit.SECONDS))
            assertEquals(signer.inputStream.bufferedReader().readText(), 0, signer.exitValue())
            assertArrayEquals(first, open(dir).vote("pay-a"))
        } finally {
            child?.destroyForcibly()
        }
    }
}
