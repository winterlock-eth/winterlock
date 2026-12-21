package eth.winterlock.admin

import android.Manifest
import android.app.KeyguardManager
import android.content.pm.PackageManager
import android.os.Bundle
import android.os.Process
import android.security.keystore.UserNotAuthenticatedException
import android.system.Os
import android.system.OsConstants
import android.text.format.DateUtils
import android.view.WindowManager
import androidx.activity.ComponentActivity
import androidx.activity.OnBackPressedCallback
import androidx.activity.result.contract.ActivityResultContracts
import eth.winterlock.admin.core.InputException
import eth.winterlock.admin.core.QrParts
import eth.winterlock.admin.core.seedOfWords
import eth.winterlock.admin.core.wordMatches
import eth.winterlock.admin.core.wordsOfSeed
import java.io.File
import java.math.BigDecimal
import java.security.SecureRandom
import java.util.concurrent.Executors

/** Disposable two-nonce rehearsal. This activity is included only in the local prototype APK. */
class FlatActivity : ComponentActivity() {
    private val worker = Executors.newSingleThreadExecutor()
    private val random = SecureRandom()
    private val session by lazy {
        fun store(name: String, keys: SealingKeys): CompanionStore {
            val dir = File(noBackupFilesDir, name)
            check(dir.isDirectory || dir.mkdir())
            syncDir(noBackupFilesDir)
            return CompanionStore(dir, keys, ::syncDir)
        }
        FlatSession(store("flat-local-v2", AndroidSealingKeys.flatPrototype()),
            store("flat-manager-v1", AndroidSealingKeys.flatManager()))
    }

    /** Once words were on screen, leaving the app ends the whole process, as in Signer. */
    private var sensitive = false
    private var managerSeed: ByteArray? = null

    private fun eraseSeed() {
        managerSeed?.fill(0)
        managerSeed = null
    }

    private fun forget() {
        clearScreen()
        eraseSeed()
        finishAndRemoveTask()
        Process.killProcess(Process.myPid())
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
    private var afterCamera: (() -> Unit)? = null
    private val permission = registerForActivityResult(ActivityResultContracts.RequestPermission()) { granted ->
        val next = afterCamera ?: return@registerForActivityResult
        afterCamera = null
        if (granted) next() else problem("Allow camera access to scan the request from the computer.")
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
        super.onStop()
        if (sensitive) forget() else if (afterCamera == null) {
            clearScreen()
            finish()
        }
    }

    override fun onDestroy() {
        eraseSeed()
        clearScreen()
        worker.shutdown()
        super.onDestroy()
    }

    private fun clearScreen() {
        screen++
        afterCamera = null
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
        if (sensitive) return forget()
        runTask("Checking this phone", {
            if (session.hasManager()) session.cold() to session.paired() else null
        }, ::startScreen)
    }

    private fun startScreen(profile: Pair<Boolean, Boolean>?) {
        val p = Page(this)
        p.title(getString(R.string.app_name))
        p.warn("Anvil • Chain 31337. Use test ETH only. Never enter words from a real wallet or another installation.")
        if (profile == null) {
            p.text("Make new words for the manager key. The manager approves which key can sign payments. This installation supports one profile and one pairing.")
            p.button("Make new words") { chooseProfile() }.filterTouchesWhenObscured = true
        } else {
            val (cold, paired) = profile
            p.heading(profileName(cold))
            if (paired && cold) {
                p.text("This phone is paired. Its payment key stays encrypted here. You can sign a request without typing the manager words.")
                p.button("Scan a payment or cancellation") { askCamera() }
            } else if (paired) {
                p.text("This phone is paired. The browser holds the payment key and signs payments and cancellations.")
            }
            p.text(if (paired) "To repeat this pairing, enter the same manager words made here." else "Enter the manager words made here to complete pairing.")
            p.button("Type my words", primary = !paired || !cold) { typeWords() }.filterTouchesWhenObscured = true
        }
        p.note("Use a secure lock screen. Unlock with a PIN or password within 15 minutes of signing. Only the camera needs permission.")
        p.warn("These words cannot recover the payment key or signing history. Clearing storage or changing the screen lock can permanently lose access. Never restore an older copy.")
        show(p) { finish() }
    }

    private fun profileName(cold: Boolean) = if (cold) "Both keys on this phone" else "Only manager on phone"

    private fun chooseProfile() {
        val p = Page(this)
        p.title("Where will you sign payments?")
        p.text("Choose one profile for this installation. Once you confirm your words, the choice is fixed. The computer reads the profile from your public code.")
        p.button(profileName(true)) { newWords(true) }.filterTouchesWhenObscured = true
        p.note("The phone holds a separate payment key. Review and sign every payment on this phone.")
        p.button(profileName(false), primary = false) { newWords(false) }.filterTouchesWhenObscured = true
        p.note("The phone approves pairing. The browser creates and holds the payment key and signs payments.")
        p.button("Back", primary = false) { home() }
        show(p)
    }

    // Only the fresh-word flow calls create. Retyping always checks the existing manager.
    private fun newWords(cold: Boolean, count: Int = 24) {
        sensitive = true
        val seed = ByteArray(count * 4 / 3)
        val words = try {
            random.nextBytes(seed)
            wordsOfSeed(seed)
        } finally {
            seed.fill(0)
        }
        showWords(cold, words)
    }

    private fun showWords(cold: Boolean, words: List<String>) {
        val p = Page(this)
        p.title("Your new manager words")
        p.heading(profileName(cold))
        p.text("Write these ${words.size} words on paper, in order. Keep the paper off the computer. This phone won’t save the words.")
        val half = words.size / 2
        p.mono((0 until half).joinToString("\n") { i ->
            "%2d %-9s %2d %s".format(i + 1, words[i], i + half + 1, words[i + half])
        }, 18f)
        p.button("I wrote them down") { checkWords(cold, words) }.filterTouchesWhenObscured = true
        val other = if (words.size == 24) 12 else 24
        p.button("Make $other words instead", primary = false) { newWords(cold, other) }.filterTouchesWhenObscured = true
        p.button("Forget the words and close", primary = false) { forget() }
        show(p, ::forget)
    }

    private fun checkWords(cold: Boolean, words: List<String>) {
        val positions = (1..words.size).shuffled(random).take(3).sorted()
        val p = Page(this)
        p.title("Check your paper")
        p.text("Type these three words from what you wrote down. This confirms your choice of profile.")
        val pad = WordPad(this, positions.map { "Word $it" }) { answers ->
            val wrong = positions.zip(answers).filter { (at, a) -> !wordMatches(words, at.toUInt(), a) }.map { it.first }
            if (wrong.isEmpty()) {
                unlock(seedOfWords(words.joinToString(" ")), cold)
            } else {
                val q = Page(this)
                q.title("Check the words again")
                q.error("Check the spelling and position of ${wrong.joinToString(" and ") { "word $it" }} on your paper.")
                q.button("Show the words again") { showWords(cold, words) }
                q.button("Check again", primary = false) { checkWords(cold, words) }
                show(q) { showWords(cold, words) }
            }
        }
        p.add(pad.view)
        show(p) { showWords(cold, words) }
    }

    private fun typeWords(count: Int = 24) {
        sensitive = true
        val p = Page(this)
        p.title("Your $count manager words")
        p.warn("Only enter the words made by this installation. Never enter real wallet words.")
        p.text("Type the first letters on these keys. Four letters are enough.")
        val pad = WordPad(this, (1..count).map { "Word $it" }) { words ->
            val seed = try {
                seedOfWords(words.joinToString(" "))
            } catch (_: InputException) {
                val q = Page(this)
                q.title("Check the words and their order")
                q.button("Type them again") { typeWords(count) }
                q.button("Forget the words and close", primary = false) { forget() }
                show(q, ::forget)
                return@WordPad
            }
            unlock(seed, null)
        }
        p.add(pad.view)
        val other = if (count == 24) 12 else 24
        p.button("I have $other words", primary = false) { typeWords(other) }
        show(p, ::forget)
    }

    private fun unlock(seed: ByteArray, createCold: Boolean?) {
        managerSeed = seed
        runTask(if (createCold == null) "Checking the manager key" else "Making the keys", {
            val setup = if (createCold == null) session.open(seed) else session.create(seed, createCold)
            setup to session.paired()
        }) { (setup, paired) -> publicCode(setup, paired) }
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
                        is FlatSession.WrongManager -> "These words do not match this phone’s manager. Check your paper and try again."
                        is FlatSession.StaleReview -> "The signing history changed during review. Scan the request again."
                        is FlatSession.ExpiredReview -> "The approvals expired before you approved them. Scan the pairing request again."
                        is UserNotAuthenticatedException -> "Lock the phone, unlock it with your PIN or password and retry."
                        is InputException, is IllegalArgumentException -> "The request or stored history failed validation. Check the key, registration and nonce. A retry requires the exact same request."
                        else -> "Check that the test key exists and unlock the phone again. If storage or the key is damaged, stop using this demo. Never reset or restore the history."
                    })
                }
            }
        }
    }

    private fun problem(message: String) {
        eraseSeed()
        val p = Page(this)
        p.title("No reply released")
        p.error(message)
        p.button(if (sensitive) "Forget the words and close" else "Back") { home() }
        if (!sensitive) p.button("Close", primary = false) { finish() }
        show(p) { if (sensitive) forget() else finish() }
    }

    private fun askCamera(setup: ByteArray? = null) {
        if (!packageManager.hasSystemFeature(PackageManager.FEATURE_CAMERA_ANY)) {
            return problem("This demo requires a camera on the phone.")
        }
        playback?.stop()
        if (checkSelfPermission(Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED) return scan(setup)
        afterCamera = { scan(setup) }
        permission.launch(Manifest.permission.CAMERA)
    }

    private fun scan(setup: ByteArray?) {
        val p = Page(this)
        p.title(if (setup == null) "Scan a payment or cancellation" else "Scan the pairing request")
        p.note("Point the camera at the single QR code on the computer. You will review the details before approving.")
        val hint = p.label("", 15f, Ink.BAD)
        val camera = Scanner(this) { code ->
            when {
                setup != null && code.text.startsWith("WLF2:P:") ->
                    runTask("Checking the pairing request", { session.pairing(code.text) }) { pairing ->
                        reviewPair(setup, pairing)
                    }
                setup == null && code.text.startsWith("WLF1:T:") ->
                    runTask("Checking the request", { session.review(code.text) }, ::review)
                else -> hint.setText(if (setup == null) R.string.scan_payment else R.string.scan_pairing)
            }
        }
        p.add(camera.view, height = dp(340))
        p.add(hint)
        p.button("Cancel", primary = false) { home() }
        show(p)
        scanner = camera
        camera.start()
    }

    private fun reviewPair(setup: ByteArray, request: FlatSession.Pairing) {
        val d = request.display
        val cold = setup[0].toInt() == 0x43
        if (cold != d.cold || (cold && !d.material.equals("0x${hex(setup.copyOfRange(33, 65))}", ignoreCase = true))) {
            return problem("The requested payment key or profile differs from this phone’s setup.")
        }
        val p = Page(this)
        val renews = request.renews
        p.title(when {
            request.repeat -> "Review pairing retry"
            renews != null -> "Renew pairing"
            else -> "Pair and enable payments"
        })
        p.heading(profileName(cold))
        p.text("Local Anvil • Chain 31337 • Initial era 1. Configure this owner and grant the D6 payment key permission to sign for the Safe at nonces 0 and 1. Pairing sends no ETH.")
        p.note("Pairing keeps the owner in era 1. This phone cannot approve an owner reset.")
        val until = DateUtils.formatDateTime(this, d.deadline.toLong() * 1000, DateUtils.FORMAT_SHOW_TIME)
        if (renews != null) {
            val earlier = DateUtils.formatDateTime(this, renews.toLong() * 1000,
                DateUtils.FORMAT_SHOW_DATE or DateUtils.FORMAT_SHOW_TIME)
            p.warn(getString(R.string.pairing_renews, earlier, until))
        } else {
            p.text(getString(R.string.pairing_expires, until))
        }
        if (cold) {
            p.note("This phone holds the payment key and must approve payments and cancellations.")
        } else {
            p.warn("The browser holds the payment key. It can sign payments and cancellations without this phone.")
        }
        p.warn("The computer supplies the account details. Compare every value with your local deployment before approving.")
        p.heading("SAFE")
        p.mono(d.safe)
        p.heading("OWNER")
        p.mono(d.owner)
        p.heading("MANAGER PUBLIC KEY")
        p.mono("0x${hex(setup.copyOfRange(1, 33))}", 15f)
        p.heading("D6 PAYMENT KEY • PUBLIC TREE MATERIAL")
        p.mono(d.material, 15f)
        p.heading("REGISTRATION FINGERPRINT")
        p.mono(d.registration, 15f)
        if (request.repeat) p.warn("This pair of operations was already recorded. Approve only to return the same reply.")
        confirm(p, when {
            request.repeat -> "Approve pairing retry"
            renews != null -> "Sign pairing again"
            else -> "Pair and enable payments"
        }) {
            val seed = managerSeed ?: return@confirm problem("Enter this phone’s manager words again.")
            runTask("Recording and signing both operations", { session.pair(request, seed) }) { reply ->
                eraseSeed()
                if (reply.size != 9328) return@runTask problem("Unexpected pairing reply size.")
                val page = Page(this)
                page.title("Pairing signed")
                page.text("Play this reply to the computer. It includes both approvals and takes up to five minutes. If packets are missing, stay on this screen and replay it.")
                page.note(if (cold) "Once the computer accepts the reply, scan the payment request." else "Once the computer accepts the reply, tap Forget the words and close. Sign payments in the browser.")
                sendReply(page, reply, cold)
            }
        }
    }

    private fun confirm(p: Page, label: String, onApprove: () -> Unit) {
        val approve = p.button(label, onClick = onApprove)
        approve.filterTouchesWhenObscured = true
        approve.isEnabled = false
        approve.postDelayed({ approve.isEnabled = true }, 1200)
        p.button("Reject", primary = false) { home() }
        show(p)
    }

    private fun review(request: FlatSession.Review) {
        val d = request.display
        val p = Page(this)
        if (d.binding) return problem("Use the pairing request to authorize this key.")
        val operation = if (d.cancel) "cancellation" else "ETH payment"
        p.title(if (d.repeat) "Review exact retry • $operation" else "Review $operation")
        p.heading("LOCAL ANVIL • CHAIN 31337")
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
            d.cancel -> "Sign cancellation"
            else -> "Sign ETH payment"
        }
        confirm(p, label) {
            runTask("Saving and checking the reservation", { session.approve(request) }) { reply ->
                if (reply.size != 1704) return@runTask problem("Unexpected signed envelope size.")
                val page = Page(this)
                page.title(if (d.cancel) "Cancellation signed" else "Payment signed")
                page.note("Nonce ${d.nonce}. The phone cannot confirm execution. Play the signed reply to the local demo.")
                sendReply(page, reply, true)
            }
        }
    }

    private fun hex(bytes: ByteArray) = bytes.joinToString("") { "%02X".format(it) }

    private fun publicCode(setup: ByteArray, paired: Boolean) {
        if (setup.size != 65 || setup[0].toInt() !in listOf(0x43, 0x48)) return problem("Unexpected public key data.")
        val cold = setup[0].toInt() == 0x43
        val p = Page(this)
        p.title("Pair this phone")
        p.heading(profileName(cold))
        p.text(if (paired) "Already paired. Scan the original pairing request to repeat that approval." else "Send this public code. Check that the computer shows the same profile, then scan the pairing request.")
        p.heading("MANAGER PUBLIC KEY")
        p.mono("0x${hex(setup.copyOfRange(1, 33))}", 15f)
        if (cold) {
            p.heading("D6 PAYMENT KEY • PUBLIC TREE MATERIAL")
            p.mono("0x${hex(setup.copyOfRange(33, 65))}", 15f)
        }
        val audio = CompanionPlayback(p, setup, worker)
        p.button("Scan pairing request", primary = false) { askCamera(setup) }
        p.add(QrView(this), bottom = 10).show(qrBitmap("WLF2:K:${hex(setup)}"))
        p.button("Forget the words and close", primary = false) { forget() }
        show(p, ::forget)
        playback = audio
    }

    private fun sendReply(p: Page, reply: ByteArray, cold: Boolean) {
        val qr = QrView(this)
        // The desktop takes raw audio. UR:BYTES wraps the envelope as a CBOR byte string.
        val codes = QrParts(byteArrayOf(0x59, (reply.size shr 8).toByte(), reply.size.toByte()) + reply)
        val audio = CompanionPlayback(p, reply, worker)
        if (cold) p.button("Scan next request", primary = false) { askCamera() }
        p.button(if (sensitive) "Forget the words and close" else "Done", primary = false) { home() }
        p.add(qr, bottom = 10)
        show(p)
        playback = audio
        parts = codes
        animation = Animation(qr, 250, { codes.nextPart() }, {}).also { it.start() }
    }
}
