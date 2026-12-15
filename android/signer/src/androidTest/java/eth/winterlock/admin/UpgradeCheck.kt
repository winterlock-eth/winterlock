package eth.winterlock.admin

import android.app.Activity
import android.app.Instrumentation
import android.os.Bundle
import android.system.Os
import android.system.OsConstants
import java.io.File
import java.security.MessageDigest

/** Only in the test APK. The shell harness runs each phase in a different process. */
class UpgradeCheck : Instrumentation() {
    private lateinit var phase: String

    override fun onCreate(arguments: Bundle) {
        super.onCreate(arguments)
        phase = arguments.getString("phase") ?: error("Missing phase")
        start()
    }

    override fun onStart() {
        val result = Bundle()
        try {
            check(phase in setOf("seed", "interrupted", "verify"))
            exercise(phase == "seed")
            result.putString("result", "UPGRADE_${phase.uppercase()}_OK")
            finish(Activity.RESULT_OK, result)
        } catch (e: Throwable) {
            // Report the step, never the wallet state, words or QR contents.
            result.putString("failed", "${e.javaClass.simpleName} at ${e.stackTrace.firstOrNull()}")
            finish(Activity.RESULT_CANCELED, result)
        }
    }

    private fun sync(dir: File) {
        val fd = Os.open(dir.path, OsConstants.O_RDONLY, 0)
        try { Os.fsync(fd) } finally { Os.close(fd) }
    }

    /** A public synthetic state in its own directory and Keystore namespace.
     * Each phase runs in a new process. No wallet files or keys are opened. */
    private fun exercise(seed: Boolean) {
        val app = targetContext
        val dir = File(app.noBackupFilesDir, "upgrade-fixture")
        if (seed) check(dir.mkdir()) else check(dir.isDirectory)
        val ring = AndroidSealingKeys.upgradeFixture()
        val store = CompanionStore(dir, ring, ::sync)
        val initial = ByteArray(32) { it.toByte() }
        val record = initial + byteArrayOf(1)
        if (seed) {
            check(ring.aliases().isEmpty())
            store.openOrCreate({ initial.copyOf() }) { check(it.contentEquals(initial)) }
            val first = ring.aliases().single()
            store.approve({
                check(it.contentEquals(initial))
                record.copyOf()
            }) {
                check(it.contentEquals(record))
                check(ring.aliases().single() != first)
            }
        }

        val file = File(dir, "testnet-signer.v1")
        val snapshot = file.readBytes()
        val hash = MessageDigest.getInstance("SHA-256").digest(snapshot).joinToString("") { "%02x".format(it) }
        val saved = app.getSharedPreferences("upgrade-test", 0)
        if (seed) check(saved.edit().putString("snapshot", hash).commit())
        else check(saved.getString("snapshot", null) == hash)
        val current = ring.aliases().single()
        store.readOnly { check(it.contentEquals(record)) }
        // A retry across process or package replacement must keep the same ciphertext.
        store.approve({ it.copyOf() }) { check(it.contentEquals(record)) }
        check(ring.aliases().single() == current)
        check(file.readBytes().contentEquals(snapshot))

        if (phase == "verify") {
            val advanced = record + byteArrayOf(2)
            store.approve({
                check(it.contentEquals(record))
                advanced.copyOf()
            }) {
                check(it.contentEquals(advanced))
                check(ring.aliases().single() != current)
            }
            CompanionStore(dir, ring, ::sync).readOnly { check(it.contentEquals(advanced)) }
        }
    }
}
