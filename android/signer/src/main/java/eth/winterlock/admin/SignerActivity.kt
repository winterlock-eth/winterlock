package eth.winterlock.admin

import android.Manifest
import android.app.KeyguardManager
import android.content.pm.PackageManager
import android.os.Bundle
import android.os.Process
import android.security.keystore.UserNotAuthenticatedException
import android.system.Os
import android.system.OsConstants
import android.view.WindowManager
import androidx.activity.ComponentActivity
import androidx.activity.OnBackPressedCallback
import androidx.activity.result.contract.ActivityResultContracts
import eth.winterlock.admin.core.Collector
import eth.winterlock.admin.core.InputException
import eth.winterlock.admin.core.Manager
import eth.winterlock.admin.core.QrParts
import eth.winterlock.admin.core.seedOfCompactSeedQr
import eth.winterlock.admin.core.seedOfSeedQr
import eth.winterlock.admin.core.seedOfWords
import eth.winterlock.admin.core.wordMatches
import eth.winterlock.admin.core.wordsOfSeed
import java.io.File
import java.security.SecureRandom
import java.util.concurrent.Executors

/** The signer for the extension's requests (docs/signer-protocol.md). Testnets only. */
class SignerActivity : ComponentActivity() {
    private val worker = Executors.newSingleThreadExecutor()
    private val random = SecureRandom()
    private val session by lazy {
        // Never the directory or the aliases of an earlier version, whose keys mean something else.
        val dir = File(noBackupFilesDir, "signer-v1")
        check(dir.isDirectory || dir.mkdir())
        syncDir(noBackupFilesDir)
        WalletSession(CompanionStore(dir, AndroidSealingKeys.signer(), ::syncDir))
    }

    /** Once words were on screen, leaving the app ends the whole process. */
    private var sensitive = false

    private fun forget() {
        clearScreen()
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
    private var collector: Collector? = null
    private var animation: Animation? = null
    private var parts: QrParts? = null
    private var playback: CompanionPlayback? = null
    private var afterCamera: (() -> Unit)? = null
    private val permission = registerForActivityResult(ActivityResultContracts.RequestPermission()) { granted ->
        val next = afterCamera ?: return@registerForActivityResult
        afterCamera = null
        if (granted) next() else problem("Allow camera access to scan QR codes.")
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
        clearScreen()
        worker.shutdown()
        super.onDestroy()
    }

    private fun clearScreen() {
        screen++
        afterCamera = null
        scanner?.stop()
        scanner = null
        collector?.close()
        collector = null
        playback?.stop()
        playback = null
        animation?.stop()
        animation = null
        parts?.close()
        parts = null
        brightness(false)
    }

    private fun brightness(full: Boolean) {
        window.attributes = window.attributes.apply {
            screenBrightness = if (full) 1f else WindowManager.LayoutParams.BRIGHTNESS_OVERRIDE_NONE
        }
    }

    private fun show(p: Page, onBack: () -> Unit = ::home) {
        clearScreen()
        back = onBack
        setContentView(p.view)
    }

    private fun leave(p: Page, otherwise: String = "Back") {
        p.button(if (sensitive) "Forget the words and close" else otherwise, primary = false) { home() }
    }

    // --- start ---

    private fun home() {
        if (sensitive) return forget()
        val p = Page(this)
        p.title(getString(R.string.app_name))
        if (session.exists()) {
            p.text("Scan the code that the Winterlock extension shows. You will see what it asks before you approve.")
            p.button("Scan a request") { withCamera(::scanRequest) }.filterTouchesWhenObscured = true
            p.button("Connect a computer", primary = false) { runTask("Opening the wallet", session::setupCode, ::connect) }
        } else {
            p.text("This phone approves payments for your wallet. It never goes online.")
            p.button("Make new words") { newWords(24) }.filterTouchesWhenObscured = true
            p.button("I have words", primary = false) { restore() }.filterTouchesWhenObscured = true
        }
        p.warn("For test networks only. Don't use the words of a wallet that holds real money.")
        p.note("Set a screen lock. Unlock the phone with your PIN or password within 15 minutes of signing.")
        p.note("Clearing the app's storage, uninstalling it or removing the screen lock deletes this phone's payment keys. Your words can then approve new ones.")
        show(p) { finish() }
    }

    private fun connect(code: ByteArray) {
        val p = Page(this)
        p.title("Connect a computer")
        p.text("In the extension, choose to set up with a phone and scan this code. It holds only your public key.")
        reply(p, code, audio = false)
    }

    // --- words ---

    private fun newWords(count: Int) {
        sensitive = true
        val seed = ByteArray(count * 4 / 3)
        val words = try {
            random.nextBytes(seed)
            wordsOfSeed(seed)
        } finally {
            seed.fill(0)
        }
        showWords(words)
    }

    private fun showWords(words: List<String>) {
        val p = Page(this)
        p.title("Your recovery words")
        p.text("Write these ${words.size} words on paper, in order. Keep the paper away from the computer. This phone won't save the words, and you need them to connect or change keys.")
        val half = words.size / 2
        p.mono((0 until half).joinToString("\n") { i ->
            "%2d %-9s %2d %s".format(i + 1, words[i], i + half + 1, words[i + half])
        }, 18f)
        p.button("I wrote them down") { checkWords(words) }.filterTouchesWhenObscured = true
        val other = if (words.size == 24) 12 else 24
        p.button("Make $other words instead", primary = false) { newWords(other) }.filterTouchesWhenObscured = true
        leave(p)
        show(p, ::forget)
    }

    private fun checkWords(words: List<String>) {
        val positions = (1..words.size).shuffled(random).take(3).sorted()
        val p = Page(this)
        p.title("Check your paper")
        p.text("Type these three words from what you wrote down.")
        val pad = WordPad(this, positions.map { "Word $it" }) { answers ->
            val wrong = positions.zip(answers).filter { (at, a) -> !wordMatches(words, at.toUInt(), a) }.map { it.first }
            if (wrong.isEmpty()) {
                create(seedOfWords(words.joinToString(" ")))
            } else {
                val q = Page(this)
                q.title("Check the words again")
                q.error("Check the spelling and position of ${wrong.joinToString(" and ") { "word $it" }} on your paper.")
                q.button("Show the words again") { showWords(words) }
                q.button("Check again", primary = false) { checkWords(words) }
                show(q) { showWords(words) }
            }
        }
        p.add(pad.view)
        show(p) { showWords(words) }
    }

    private fun restore() {
        val p = Page(this)
        p.title("Use your words on this phone")
        p.text("The words give back the key that manages your wallet. They don't give back payment keys, so the computer will ask you to approve a new one.")
        askWords(p, ::create)
        show(p)
    }

    private fun askWords(p: Page, then: (ByteArray) -> Unit) {
        p.button("Type my words") { typeWords(24, then) }.filterTouchesWhenObscured = true
        p.button("Scan a SeedQR", primary = false) { withCamera { scanSeed(then) } }.filterTouchesWhenObscured = true
        leave(p)
    }

    private fun typeWords(count: Int, then: (ByteArray) -> Unit) {
        sensitive = true
        val p = Page(this)
        p.title("Your $count words")
        p.text("Type each word's first letters on these keys. Four letters are always enough.")
        val pad = WordPad(this, (1..count).map { "Word $it" }) { words ->
            val seed = try {
                seedOfWords(words.joinToString(" "))
            } catch (e: InputException) {
                val q = Page(this)
                q.title("Check the words and their order")
                q.error(e.message ?: "")
                q.button("Type them again") { typeWords(count, then) }
                leave(q)
                show(q, ::forget)
                return@WordPad
            }
            then(seed)
        }
        p.add(pad.view)
        val other = if (count == 24) 12 else 24
        p.button("I have $other words", primary = false) { typeWords(other, then) }
        show(p, ::forget)
    }

    private fun scanSeed(then: (ByteArray) -> Unit) {
        sensitive = true
        val p = Page(this)
        p.title("Scan your SeedQR")
        val hint = p.label("", 15f, Ink.BAD)
        val camera = Scanner(this) { code ->
            val bytes = code.bytes
            val digits = code.text.trim()
            try {
                when {
                    digits.isNotEmpty() && digits.all { it.isDigit() } -> then(seedOfSeedQr(digits))
                    bytes != null -> then(seedOfCompactSeedQr(bytes))
                    else -> hint.text = "That QR code isn't a SeedQR."
                }
            } catch (e: InputException) {
                hint.text = e.message
            }
        }
        p.add(camera.view, height = dp(300), bottom = 8)
        p.add(hint, bottom = 8)
        leave(p)
        show(p, ::forget)
        scanner = camera
        camera.start()
    }

    /** The words become the manager's key on the worker, and are gone when it returns. */
    private fun <T> withManager(seed: ByteArray, use: (Manager) -> T): T = try {
        Manager(seed)
    } finally {
        seed.fill(0)
    }.use(use)

    private fun create(seed: ByteArray) = runTask("Making the key", {
        withManager(seed) { session.create(it) }
        session.setupCode()
    }, ::connect)

    // --- requests ---

    private fun withCamera(then: () -> Unit) {
        if (!packageManager.hasSystemFeature(PackageManager.FEATURE_CAMERA_ANY)) {
            return problem("The signer needs a camera.")
        }
        if (checkSelfPermission(Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED) return then()
        afterCamera = then
        permission.launch(Manifest.permission.CAMERA)
    }

    private fun scanRequest() {
        val p = Page(this)
        p.title("Scan the request")
        p.text("Point the camera at the moving code on the computer. Hold still until it is complete.")
        val progress = p.label("", 15f, Ink.DIM)
        val hint = p.label("", 15f, Ink.BAD)
        val read = Collector()
        val camera = Scanner(this) { code ->
            try {
                val at = read.take(code.text)
                hint.text = ""
                progress.text = "Read ${at.have} of ${at.of} parts"
                val request = if (at.done) read.message() else null
                if (request != null) runTask("Checking the request", { session.review(request) }, ::review)
            } catch (e: InputException) {
                hint.text = e.message
            }
        }
        p.add(camera.view, height = dp(340), bottom = 8)
        p.add(progress)
        p.add(hint, bottom = 8)
        leave(p, "Cancel")
        show(p)
        scanner = camera
        collector = read
        camera.start()
    }

    private fun review(request: WalletSession.Review) {
        val d = request.display
        val p = Page(this)
        val tx = d.transaction
        if (tx != null) p.transferDetails(tx) else p.title(d.title)
        for (line in d.lines) {
            p.heading(line.label)
            if (line.value.startsWith("0x")) p.mono(addressText(line.value), 15f) else p.text(line.value)
        }
        d.warnings.forEach { p.warn(it) }
        confirm(p, if (d.confirmTwice) "Continue" else "Approve") {
            if (d.confirmTwice) confirmAgain(request) else approve(request)
        }
    }

    private fun confirmAgain(request: WalletSession.Review) {
        val d = request.display
        val p = Page(this)
        val tx = d.transaction
        if (tx != null) {
            p.rawCallConfirmation(tx)
        } else {
            p.title("Are you sure?")
            p.text(d.title)
            d.warnings.forEach { p.warn(it) }
        }
        confirm(p, "Approve") { approve(request) }
    }

    /** The button works only after a moment on screen, and never through another app's window. */
    private fun confirm(p: Page, label: String, onApprove: () -> Unit) {
        val approve = p.button(label, onClick = onApprove)
        approve.filterTouchesWhenObscured = true
        approve.isEnabled = false
        approve.postDelayed({ approve.isEnabled = true }, 1200)
        p.button("Reject", primary = false) { home() }
        show(p)
    }

    private fun approve(request: WalletSession.Review) {
        if (!request.display.needsWords) {
            return runTask("Signing", { session.approve(request, null) }) { signed(it, single = true) }
        }
        val p = Page(this)
        p.title("Enter your recovery words")
        p.text("This changes which keys control your wallet, so it needs your words.")
        askWords(p) { seed ->
            runTask("Signing", { withManager(seed) { session.approve(request, it) } }) { signed(it, single = false) }
        }
        show(p)
    }

    private fun signed(bytes: ByteArray, single: Boolean) {
        val p = Page(this)
        p.title("Show this to the computer")
        p.text("Hold the phone in front of the computer's camera until the computer says it has everything.")
        reply(p, bytes, audio = single)
    }

    private fun reply(p: Page, bytes: ByteArray, audio: Boolean) {
        val codes = QrParts(bytes)
        val qr = p.add(QrView(this), bottom = 8)
        val shown = p.note("")
        val sound = if (audio) CompanionPlayback(p, bytes, worker) else null
        leave(p, "Done")
        show(p)
        brightness(true)
        parts = codes
        playback = sound
        animation = Animation(qr, 250, { codes.nextPart() }) { n -> shown.text = "Code $n, ${codes.fragments()} parts" }
            .also { it.start() }
    }

    // --- work and trouble ---

    /** Navigation or backgrounding drops the result. A recorded approval is recovered by scanning
     * the same request again. No failure path makes a replacement key. */
    private fun <T> runTask(title: String, action: () -> T, done: (T) -> Unit) {
        val lock = getSystemService(KeyguardManager::class.java)
        if (lock == null || !lock.isDeviceSecure || lock.isDeviceLocked) {
            return problem("Set a screen lock and unlock the phone before using the signer.")
        }
        val p = Page(this)
        p.title(title)
        p.note("Keep the app open. This can take a while on an older phone.")
        show(p) {}
        val current = screen
        worker.execute {
            val result = runCatching(action)
            runOnUiThread {
                if (screen != current || isFinishing || isDestroyed) return@runOnUiThread
                result.fold(done) { error ->
                    problem(when (error) {
                        is WalletSession.WrongWords -> "These words belong to a different wallet. Check your paper and scan the request again."
                        is WalletSession.StaleReview -> "This phone signed something else during the review. Scan the request again."
                        is UserNotAuthenticatedException -> "Lock the phone, unlock it with your PIN or password, and try again."
                        is InputException -> error.message ?: "The phone refused this request."
                        else -> "The phone couldn't open its stored wallet. Lock and unlock the phone, then try again. Don't clear the app's storage."
                    })
                }
            }
        }
    }

    private fun problem(message: String) {
        val p = Page(this)
        p.title("Nothing was signed")
        p.error(message)
        leave(p)
        show(p)
    }
}
