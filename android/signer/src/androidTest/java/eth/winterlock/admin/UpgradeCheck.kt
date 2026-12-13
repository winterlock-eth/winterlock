package eth.winterlock.admin

import android.app.Activity
import android.app.Instrumentation
import android.os.Bundle
import android.system.Os
import android.system.OsConstants
import eth.winterlock.admin.core.AdminKey
import eth.winterlock.admin.core.Verdict
import eth.winterlock.admin.core.companionIdentity
import eth.winterlock.admin.core.loggedAnswer
import eth.winterlock.admin.core.newCompanion
import eth.winterlock.admin.core.readRequest
import eth.winterlock.admin.core.reviewCompanion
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

    private fun fixture(name: String) = context.assets.open(name).bufferedReader().use { it.readLines() }

    private fun exercise(seed: Boolean) {
        val app = targetContext
        val log = SignedLog(File(app.filesDir, "signed.log"), ::sync)
        val saved = app.getSharedPreferences("upgrade-test", 0)
        fun compare(name: String, data: ByteArray) {
            val digest = MessageDigest.getInstance("SHA-256").digest(data).joinToString("") { "%02x".format(it) }
            if (seed) check(saved.edit().putString(name, digest).commit())
            else check(saved.getString(name, null) == digest)
        }
        val (pairing, enroll, send) = fixture("companion-requests.txt")
        AdminKey.fromSeed(ByteArray(16) { 1 }).use { key ->
            val request = readRequest(pairing)
            if (seed) {
                check(log.read().isEmpty())
                val answer = key.sign(request, null)
                log.write(key.logRecords(log.read(), request, answer))
            }
            val records = log.read()
            val entry = records.single()
            compare("admin", loggedAnswer(entry).bytes())
            check(key.verdict(records, request) == Verdict.Sign)
            check(key.recorded(records, request, key.sign(request, null)))
            // Model a conflicting operation digest at the same number without changing storage.
            val other = entry.copy(digest = "0x" + "00".repeat(32))
            check(key.verdict(listOf(other), request) is Verdict.Refused)
            if (!BuildConfig.COMPANION_PHONE) return

            val ring = AndroidSealingKeys()
            val store = CompanionStore(app.noBackupFilesDir, ring, ::sync)
            if (seed) store.openOrCreate({ newCompanion(key, ByteArray(32) { 2 }) }) { companionIdentity(key, it) }
            val identity = store.readOnly { companionIdentity(key, it) }
            check(identity.key == request.view().key)
            compare("identity", identity.qr.toByteArray())
            fun approve(code: String, expectedRepeat: Boolean) =
                store.readOnly { reviewCompanion(key, records, it, code, ByteArray(32) { 5 }) }.use { review ->
                    check(review.details().repeat == expectedRepeat)
                    store.approve(review::reserve, review::signReserved).use { it.bytes() }
                }
            compare("certificate", approve(enroll, !seed))
            compare("first-payment", approve(send, !seed))
            if (phase == "verify") {
                // A new test transfer at nonce 1 is still possible. Retrying nonce 0 must
                // keep using exactly the recorded signature after the log advances.
                val second = fixture("companion-actions.txt")[2]
                val bytes = approve(second, false)
                check(bytes.contentEquals(approve(second, true)))
                compare("first-payment", approve(send, true))
            }
        }
    }
}
