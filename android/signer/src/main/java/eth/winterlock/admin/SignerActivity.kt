package eth.winterlock.admin

import android.Manifest
import android.app.KeyguardManager
import android.content.pm.PackageManager
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.Process
import android.os.SystemClock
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
import eth.winterlock.admin.core.NextWords
import eth.winterlock.admin.core.QrParts
import eth.winterlock.admin.core.WalletAbout
import eth.winterlock.admin.core.seedOfCompactSeedQr
import eth.winterlock.admin.core.seedOfSeedQr
import eth.winterlock.admin.core.seedOfWords
import eth.winterlock.admin.core.walletNetworks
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

    /** The key of the words that just set this phone up, kept only until the app is left, so that
     * the computer's first request needs no second typing. Never stored. */
    private var held: WordKeys? = null

    /** A change of words that other networks still have to follow. */
    private var changing: WordChange? = null
    private val timer = Handler(Looper.getMainLooper())

    private fun drop() {
        held?.close()
        held = null
        keep(null)
    }

    /** Takes the place of the change kept so far, and is gone when its time is over. */
    private fun keep(change: WordChange?) {
        timer.removeCallbacksAndMessages(null)
        if (changing !== change) changing?.close()
        val left = change?.left ?: 0
        if (left == 0L) change?.close()
        changing = change.takeIf { left > 0 }
        if (left > 0) timer.postDelayed({ keep(null) }, left)
    }

    private fun forget() {
        drop()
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
        drop()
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
            p.button("Connect a computer", primary = false) { runTask("Opening the wallet", ::identity, ::connect) }
        } else {
            p.text("This phone approves payments for your wallet. It never goes online. It reads the computer's codes with its camera.")
            // The camera is asked for here, before any words exist: Android's question would
            // otherwise come up at the first scan, when leaving the app forgets the words.
            p.button("Make new words") { withCamera { newWords(24, NEW_WALLET, ::create) } }.filterTouchesWhenObscured = true
            p.button("I have words", primary = false) { withCamera(::restore) }.filterTouchesWhenObscured = true
            p.button("Guard someone's wallet", primary = false) { guardian() }.filterTouchesWhenObscured = true
        }
        p.warn("For test networks only. Don't use the words of a wallet that holds real money.")
        p.note("Set a screen lock. Unlock the phone with your PIN or password within 15 minutes of signing.")
        p.note("Clearing the app's storage, uninstalling it or removing the screen lock deletes the keys kept on this phone. A wallet's words can then approve new payment keys. A guardian has to be added again by the wallet's owner.")
        show(p) { finish() }
    }

    private fun identity() = session.about() to session.setupCode()

    private fun connect(phone: Pair<WalletAbout, ByteArray>) {
        val (about, code) = phone
        val safe = about.safe
        val p = Page(this)
        if (about.guardian) {
            p.title("This phone is a guardian")
            p.text("The wallet's owner chooses to add a guardian in their extension and scans this code. It holds only this phone's public key.")
            p.heading(if (safe == null) "Guards" else "Guards the wallet with this Safe")
            if (safe == null) p.text("No wallet yet.") else p.mono(addressText(safe), 15f)
            p.heading("Guardian key")
        } else {
            p.title("Connect a computer")
            p.text("In the extension, choose to set up with a phone and scan this code. It holds only your public key.")
            if (safe != null) {
                p.heading("Your Safe on the test networks")
                p.mono(addressText(safe), 15f)
            }
            p.heading("Key of your current words")
        }
        p.mono(addressText(about.key), 13f)
        reply(p, code, audio = false) {
            if (held != null) {
                p.text("Keep the app open. When the computer shows its request for this phone's payment key, scan it here. If you leave the app first, or for any other request, you will type your words again.")
                p.button("Scan the computer's request") { withCamera(::scanRequest) }.filterTouchesWhenObscured = true
            }
        }
    }

    private fun guardian() {
        val p = Page(this)
        p.title("Guard someone's wallet")
        p.text("A guardian can hand a wallet to a new key when its owner has lost the recovery words. Do this only for someone who asked you.")
        p.text("This phone then holds a guardian key and no wallet of its own. There are no words to write down. If this phone is lost or reset, the owner adds a guardian again.")
        p.button("Make the guardian key") {
            runTask("Making the key", { session.createGuardian(); identity() }, ::connect)
        }.filterTouchesWhenObscured = true
        leave(p)
        show(p)
    }

    // --- words ---

    /** What the page of new words says, and what follows once the written copy is checked. */
    private class Paper(val title: String, val text: String)

    private fun newWords(count: Int, paper: Paper, then: (ByteArray) -> Unit) {
        sensitive = true
        val seed = ByteArray(count * 4 / 3)
        val words = try {
            random.nextBytes(seed)
            wordsOfSeed(seed)
        } finally {
            seed.fill(0)
        }
        showWords(words, paper, then)
    }

    private fun showWords(words: List<String>, paper: Paper, then: (ByteArray) -> Unit) {
        val p = Page(this)
        p.title(paper.title)
        p.text("Write these ${words.size} words on paper, in order. ${paper.text}")
        val half = words.size / 2
        p.mono((0 until half).joinToString("\n") { i ->
            "%2d %-9s %2d %s".format(i + 1, words[i], i + half + 1, words[i + half])
        }, 18f)
        p.button("I wrote them down") { checkWords(words, paper, then) }.filterTouchesWhenObscured = true
        val other = if (words.size == 24) 12 else 24
        p.button("Make $other words instead", primary = false) { newWords(other, paper, then) }.filterTouchesWhenObscured = true
        leave(p)
        show(p, ::forget)
    }

    private fun checkWords(words: List<String>, paper: Paper, then: (ByteArray) -> Unit) {
        val positions = (1..words.size).shuffled(random).take(3).sorted()
        val p = Page(this)
        p.title("Check your paper")
        p.text("Type these three words from what you wrote down.")
        val pad = WordPad(this, positions.map { "Word $it" }) { answers ->
            val wrong = positions.zip(answers).filter { (at, a) -> !wordMatches(words, at.toUInt(), a) }.map { it.first }
            if (wrong.isEmpty()) {
                then(seedOfWords(words.joinToString(" ")))
            } else {
                val q = Page(this)
                q.title("Check the words again")
                q.error("Check the spelling and position of ${wrong.joinToString(" and ") { "word $it" }} on your paper.")
                q.button("Show the words again") { showWords(words, paper, then) }
                q.button("Check again", primary = false) { checkWords(words, paper, then) }
                show(q) { showWords(words, paper, then) }
            }
        }
        p.add(pad.view)
        show(p) { showWords(words, paper, then) }
    }

    private fun restore() {
        val p = Page(this)
        p.title("Use your words on this phone")
        p.text("The words give back the key that manages your wallet. They don't give back payment keys, so the computer will ask you to approve a new one. If you changed the wallet's words, use the newest ones.")
        askWords(p, then = ::create)
        show(p)
    }

    private fun askWords(p: Page, more: (Page) -> Unit = {}, then: (ByteArray) -> Unit) {
        p.button("Type my words") { typeWords(24, then) }.filterTouchesWhenObscured = true
        p.button("Scan a SeedQR", primary = false) { withCamera { scanSeed(then) } }.filterTouchesWhenObscured = true
        more(p)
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
        // Kept past this task. Whatever drops the result closes it.
        val manager = try {
            Manager(seed)
        } finally {
            seed.fill(0)
        }
        try {
            session.create(manager)
            manager to identity()
        } catch (e: Throwable) {
            manager.close()
            throw e
        }
    }, { (manager, _) -> manager.close() }) { (manager, phone) ->
        drop()
        held = WordKeys(manager)
        connect(phone)
    }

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
        val d = request.display
        if (!d.needsWords) {
            return runTask("Signing", { session.approve(request, null) }) { signed(it, single = true) }
        }
        // Straight after setup the words' key is still here, for this phone's own payment key only.
        val manager = held
        if (manager != null && d.ownPaymentKey) {
            return runTask("Signing", { manager.use { (key) -> session.approve(request, key) } }) { signed(it, single = false) }
        }
        when (d.nextWords) {
            // The new words first, while the paper is at hand. Nothing is stored until both are in.
            NextWords.MAKE -> makeNext { next -> currentWords(request, next) }
            NextWords.TYPE -> {
                val kept = changing
                if (kept != null && kept.serves(session, request)) {
                    return runTask("Signing", { kept.approve(session, request) }) { changed(it, kept) }
                }
                currentWords(request, null)
            }
            else -> currentWords(request, null)
        }
    }

    /** New words, and whether this app just made them. */
    private class Next(val seed: ByteArray, val made: Boolean)

    /** Makes the new words, or takes the ones that another phone made in an earlier change. */
    private fun makeNext(then: (Next) -> Unit) {
        val p = Page(this)
        p.title("New recovery words")
        p.text("The phone makes new words, and you write them down on a new paper.")
        p.button("Make new words") { newWords(24, NEW_WORDS) { then(Next(it, made = true)) } }.filterTouchesWhenObscured = true
        p.text("If another network already changed to new words, use those here. Every network must have the same ones.")
        p.button("I already have the new words", primary = false) {
            typeNext("Enter the new words that the other network already uses.", then)
        }.filterTouchesWhenObscured = true
        leave(p)
        show(p)
    }

    private fun typeNext(text: String, then: (Next) -> Unit, more: (Page) -> Unit = {}) {
        val p = Page(this)
        p.title("Enter your new words")
        p.text(text)
        askWords(p, more) { then(Next(it, made = false)) }
        val onBack: () -> Unit = if (sensitive) ::forget else ::home
        show(p, onBack)
    }

    /** Asks for the words whose key the request names. [next]: the new words, if they are known already. */
    private fun currentWords(request: WalletSession.Review, next: Next?) {
        val d = request.display
        val p = Page(this)
        p.title(if (next == null) "Enter your recovery words" else "Now enter the words you used until now")
        p.text(if (next == null) "This changes which keys control your wallet, so it needs your words." else "They approve the change to the new words.")
        if (d.wordsNote.isNotEmpty()) p.warn(d.wordsNote)
        askWords(p) { seed ->
            when {
                next != null -> change(request, seed, next)
                d.nextWords == NextWords.TYPE -> newerWords(request, seed)
                else -> sign(request, seed)
            }
        }
        val onBack: () -> Unit = if (sensitive) ::forget else ::home
        show(p, onBack)
    }

    /** Another network moves to the words that were made for an earlier one. */
    private fun newerWords(request: WalletSession.Review, current: ByteArray) {
        typeNext("This network moves to the new words you made before. Enter them as well.", { change(request, current, it) }) { p ->
            p.button("I don't have them any more", primary = false) { lostNext(request, current) }.filterTouchesWhenObscured = true
        }
    }

    private fun lostNext(request: WalletSession.Review, current: ByteArray) {
        val p = Page(this)
        p.title("Make other new words?")
        p.warn("A network that already changed to the words you lost stays on them. Nobody can change its keys without those words.")
        p.text("If no network has changed yet, or you accept that, make new words again. Every other network then moves to these.")
        p.button("Make new words") { newWords(24, NEW_WORDS) { change(request, current, Next(it, made = true)) } }.filterTouchesWhenObscured = true
        leave(p)
        show(p, ::forget)
    }

    private fun sign(request: WalletSession.Review, words: ByteArray) = runTask("Signing", {
        withManager(words) { session.approve(request, it) }
    }) { signed(it, single = false) }

    /** Signs a change of words. Its keys then stay for the other networks, as long as WordChange allows. */
    private fun change(request: WalletSession.Review, words: ByteArray, next: Next) = runTask("Signing", {
        val change = try {
            val old = Manager(words)
            val new = try {
                if (next.made) Manager.made(next.seed) else Manager(next.seed)
            } catch (e: Throwable) {
                old.close()
                throw e
            }
            WordChange(old, new, walletNetworks().toSet(), SystemClock::elapsedRealtime)
        } finally {
            words.fill(0)
            next.seed.fill(0)
        }
        try {
            change.approve(session, request) to change
        } catch (e: Throwable) {
            change.close()
            throw e
        }
    }, { (_, change) -> change.close() }) { (reply, change) ->
        drop()
        changed(reply, change)
    }

    private fun changed(reply: ByteArray, change: WordChange) {
        keep(change)
        val more = changing != null
        signed(reply, single = false) { p ->
            if (more) {
                p.text("When the computer shows the request for the next network, scan it here. The phone doesn't ask for your words again until ten minutes after the first approval. Leaving the app or locking the phone ends that sooner.")
                p.button("Scan the next network's request") { withCamera(::scanRequest) }.filterTouchesWhenObscured = true
            } else {
                p.text("The computer says when the change is complete.")
            }
        }
    }

    private fun signed(bytes: ByteArray, single: Boolean, more: (Page) -> Unit = {}) {
        val p = Page(this)
        p.title("Show this to the computer")
        p.text("Hold the phone in front of the computer's camera until the computer says it has everything.")
        reply(p, bytes, audio = single) { more(p) }
    }

    private fun reply(p: Page, bytes: ByteArray, audio: Boolean, more: () -> Unit = {}) {
        val codes = QrParts(bytes)
        val qr = p.add(QrView(this), bottom = 8)
        val shown = p.note("")
        val sound = if (audio) CompanionPlayback(p, bytes, worker) else null
        more()
        leave(p, "Done")
        show(p)
        brightness(true)
        parts = codes
        playback = sound
        animation = Animation(qr, 250, { codes.nextPart() }) { n -> shown.text = "Code $n, ${codes.fragments()} parts" }
            .also { it.start() }
    }

    // --- work and trouble ---

    /** Navigation or backgrounding drops the result, which [dropped] then gets. A recorded approval
     * is recovered by scanning the same request again. No failure path makes a replacement key. */
    private fun <T> runTask(title: String, action: () -> T, done: (T) -> Unit) = runTask(title, action, {}, done)

    private fun <T> runTask(title: String, action: () -> T, dropped: (T) -> Unit, done: (T) -> Unit) {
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
                if (screen != current || isFinishing || isDestroyed) {
                    result.onSuccess(dropped)
                    return@runOnUiThread
                }
                result.fold(done) { error ->
                    problem(when (error) {
                        is WalletSession.StaleReview -> "This phone signed something else during the review. Scan the request again."
                        is UserNotAuthenticatedException -> "Lock the phone, unlock it with your PIN or password, and try again."
                        is InputException -> error.message ?: "The phone refused this request."
                        else -> "The phone couldn't open its stored wallet. Lock and unlock the phone, then try again. Don't clear the app's storage."
                    })
                }
            }
        }
    }

    private companion object {
        val NEW_WALLET = Paper(
            "Your recovery words",
            "Keep the paper away from the computer. This phone won't save the words, and you need them to connect or change keys.",
        )
        val NEW_WORDS = Paper(
            "Your new recovery words",
            "Use a new paper, and keep the old one.",
        )
    }

    private fun problem(message: String) {
        val p = Page(this)
        p.title("Nothing was signed")
        p.error(message)
        leave(p)
        show(p)
    }
}
