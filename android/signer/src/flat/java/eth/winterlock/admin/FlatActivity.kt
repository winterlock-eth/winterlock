package eth.winterlock.admin

import android.Manifest
import android.app.KeyguardManager
import android.content.pm.PackageManager
import android.os.Bundle
import android.security.keystore.UserNotAuthenticatedException
import android.system.Os
import android.system.OsConstants
import android.view.WindowManager
import androidx.activity.ComponentActivity
import androidx.activity.OnBackPressedCallback
import androidx.activity.result.contract.ActivityResultContracts
import eth.winterlock.admin.core.FlatDisplay
import eth.winterlock.admin.core.InputException
import eth.winterlock.admin.core.QrParts
import java.io.File
import java.math.BigDecimal
import java.util.concurrent.Executors

/** Disposable two-nonce rehearsal. This activity is included only in the local prototype APK. */
class FlatActivity : ComponentActivity() {
    private val worker = Executors.newSingleThreadExecutor()
    private val session by lazy {
        val dir = File(noBackupFilesDir, "flat-local-v1")
        check(dir.isDirectory || dir.mkdir())
        syncDir(noBackupFilesDir)
        FlatSession(CompanionStore(dir, AndroidSealingKeys.flatPrototype(), ::syncDir))
    }

    private fun syncDir(dir: File) {
        val fd = Os.open(dir.path, OsConstants.O_RDONLY, 0)
        try { Os.fsync(fd) } finally { Os.close(fd) }
    }

    private var screen = 0
    private var back: () -> Unit = { finish() }
    private var scanner: Scanner? = null
    private var animation: Animation? = null
    private var parts: QrParts? = null
    private var playback: CompanionPlayback? = null
    private var awaitingCamera = false
    private val permission = registerForActivityResult(ActivityResultContracts.RequestPermission()) { granted ->
        if (awaitingCamera) {
            awaitingCamera = false
            if (granted) scan() else problem("Allow camera access to scan the request from the computer.")
        }
    }

    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        window.addFlags(WindowManager.LayoutParams.FLAG_SECURE or WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        onBackPressedDispatcher.addCallback(this, object : OnBackPressedCallback(true) {
            override fun handleOnBackPressed() = back()
        })
        home()
    }

    override fun onPause() {
        playback?.stop()
        super.onPause()
    }

    override fun onStop() {
        if (!awaitingCamera) home()
        super.onStop()
    }

    override fun onDestroy() {
        clearScreen()
        worker.shutdown()
        super.onDestroy()
    }

    private fun clearScreen() {
        screen++
        awaitingCamera = false
        scanner?.stop()
        scanner = null
        playback?.stop()
        playback = null
        animation?.stop()
        animation = null
        parts?.close()
        parts = null
    }

    private fun show(p: Page, onBack: () -> Unit = ::home) {
        clearScreen()
        back = onBack
        setContentView(p.view)
    }

    private fun home() {
        val p = Page(this)
        p.title("Winterlock Signer • Flat Lab")
        p.warn("Local Anvil only • Chain 31337. This demo uses a disposable test key.")
        p.text("Create a test key here. Play its public code to the computer, then scan the QR code on the computer to connect this phone.")
        p.note("Use a secure lock screen. Unlock with a PIN or password within 15 minutes of signing.")
        p.warn("One key per installation. Clearing storage, reinstalling or changing the screen lock can permanently lose the key and its history. Never restore an older copy.")
        p.button("Create or show test key") {
            runTask("Opening the local test key", { session.openOrCreate() to session.bound() }) { (material, bound) ->
                publicCode(material, bound)
            }
        }.filterTouchesWhenObscured = true
        p.button("Scan request", primary = false) { askCamera() }
        show(p) { finish() }
    }

    /** Invalidate pending callbacks on navigation or backgrounding. A committed request can be
     * recovered by scanning that exact request again. No failure path creates a replacement key. */
    private fun <T> runTask(title: String, action: () -> T, done: (T) -> Unit) {
        val lock = getSystemService(KeyguardManager::class.java)
        if (lock == null || !lock.isDeviceSecure || lock.isDeviceLocked) {
            return problem("Set a secure screen lock and unlock the phone before using the signer.")
        }
        val p = Page(this)
        p.title(title)
        p.note("Keep the app open while the phone checks its encrypted history.")
        show(p) {}
        val current = screen
        worker.execute {
            val result = runCatching(action)
            runOnUiThread {
                if (screen != current || isFinishing || isDestroyed) return@runOnUiThread
                result.fold(done) { error ->
                    problem(when (error) {
                        is FlatSession.StaleReview -> "The signing history changed during review. Scan the request again."
                        is UserNotAuthenticatedException -> "Lock the phone, unlock it with your PIN or password and retry."
                        is InputException, is IllegalArgumentException -> "The request or stored history failed validation. Check the key, registration and nonce. A retry requires the exact same request."
                        else -> "Check that the test key exists and unlock the phone again. If storage or the key is damaged, stop using this demo. Never reset or restore the history."
                    })
                }
            }
        }
    }

    private fun problem(message: String) {
        val p = Page(this)
        p.title("No reply released")
        p.error(message)
        p.button("Back") { home() }
        show(p)
    }

    private fun askCamera() {
        if (!packageManager.hasSystemFeature(PackageManager.FEATURE_CAMERA_ANY)) {
            return problem("This demo requires a camera on the phone.")
        }
        if (checkSelfPermission(Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED) return scan()
        awaitingCamera = true
        permission.launch(Manifest.permission.CAMERA)
    }

    private fun scan() {
        val p = Page(this)
        p.title("Scan the local request")
        p.note("Point the camera at the single QR code on the computer. You will review the details before approving.")
        val camera = Scanner(this) { code ->
            runTask("Checking the request", { session.review(code.text) }, ::review)
        }
        p.add(camera.view, height = dp(340))
        p.button("Back", primary = false) { home() }
        show(p)
        scanner = camera
        camera.start()
    }

    private fun review(request: FlatSession.Review) {
        val d = request.display
        val p = Page(this)
        val operation = when {
            d.binding -> "binding"
            d.cancel -> "cancellation"
            else -> "ETH payment"
        }
        p.title(if (d.repeat) "Review exact retry • $operation" else "Review $operation")
        p.heading("LOCAL ANVIL • CHAIN 31337")
        if (d.binding) {
            p.text("Bind this phone to one Safe and owner for nonces 0 and 1. This step sends no ETH.")
            p.warn("The computer supplied the context. Independently verify the Safe, owner, tree material and registration fingerprint before binding.")
        } else {
            val eth = BigDecimal(d.amount).movePointLeft(18).stripTrailingZeros().toPlainString()
            p.heading("AMOUNT")
            p.text("$eth ETH (${d.amount} wei)")
            p.heading("RECIPIENT")
            p.mono(d.recipient)
            p.heading("SAFE NONCE")
            p.mono(d.nonce.toString())
            p.note("Direct call with empty data. Safe transaction gas, base gas and gas price are zero. No refund token or receiver.")
            p.warn("The computer supplies the nonce and registration context. This phone cannot verify the current nonce or live registration on Anvil. Check both independently.")
            if (d.cancel) {
                p.warn("Signing a zero-value call to the Safe does not cancel a payment by itself. Whichever operation executes first uses this nonce.")
            }
        }
        p.heading("SAFE")
        p.mono(d.safe)
        p.heading("OWNER")
        p.mono(d.owner)
        p.heading("PUBLIC TREE MATERIAL")
        p.mono(d.material, 15f)
        p.heading("REGISTRATION FINGERPRINT")
        p.mono(d.fingerprint, 15f)
        if (d.repeat) p.warn("Already recorded. This returns the same reply and keeps the existing history.")
        val label = when {
            d.repeat -> "Approve exact retry"
            d.binding -> "Approve binding"
            d.cancel -> "Sign cancellation"
            else -> "Sign ETH payment"
        }
        val approve = p.button(label) {
            runTask("Saving and checking the reservation", { session.approve(request) }) { reply ->
                answer(d, reply)
            }
        }
        approve.filterTouchesWhenObscured = true
        approve.isEnabled = false
        approve.postDelayed({ approve.isEnabled = true }, 1200)
        p.button("Reject", primary = false) { home() }
        show(p)
    }

    private fun hex(bytes: ByteArray) = bytes.joinToString("") { "%02X".format(it) }

    private fun publicCode(material: ByteArray, bound: Boolean) {
        val p = Page(this)
        p.title("Public test key")
        p.note(if (bound) "Already bound. Scanning the original binding request returns the same registration." else "On the computer, choose Listen for audio. Play this code, then scan the binding request.")
        p.mono("0x${hex(material)}", 15f)
        val audio = CompanionPlayback(p, material, worker)
        p.button("Scan request", primary = false) { askCamera() }
        p.add(QrView(this), bottom = 10).show(qrBitmap("WLF1:K:${hex(material)}"))
        p.button("Back", primary = false) { home() }
        show(p)
        playback = audio
    }

    private fun answer(d: FlatDisplay, reply: ByteArray) {
        if (reply.size !in 1..CompanionAudio.MAX_BYTES) return problem("Unexpected reply size.")
        val p = Page(this)
        val qr = QrView(this)
        val codes = if (d.binding) {
            if (reply.size != 32 || !"0x${hex(reply)}".equals(d.fingerprint, ignoreCase = true)) {
                return problem("Registration readback did not match the reviewed fingerprint.")
            }
            p.title("Registration saved")
            p.mono(d.fingerprint, 15f)
            qr.show(qrBitmap("WLF1:R:${hex(reply)}"))
            null
        } else {
            p.title(if (d.cancel) "Cancellation signed" else "Payment signed")
            p.note("Nonce ${d.nonce}. The phone cannot confirm execution. Play the signed reply to the local demo.")
            // The desktop takes raw audio. UR:BYTES wraps the envelope as a CBOR byte string.
            if (reply.size != 1704) return problem("Unexpected signed envelope size.")
            QrParts(byteArrayOf(0x59, (reply.size shr 8).toByte(), reply.size.toByte()) + reply)
        }
        val audio = CompanionPlayback(p, reply, worker)
        p.button("Scan next request", primary = false) { askCamera() }
        p.button("Done", primary = false) { home() }
        p.add(qr, bottom = 10)
        show(p)
        playback = audio
        if (codes != null) {
            parts = codes
            animation = Animation(qr, 250, { codes.nextPart() }, {}).also { it.start() }
        }
    }
}
