package eth.winterlock.admin

import eth.winterlock.admin.core.Manager

/**
 * Keys of typed words that stay in memory for a while. The screen may close them while the worker
 * signs with them. The generated [Manager] doesn't allow that: a closed one that is passed to the
 * core reads freed memory. So here a closed key is never used again, and one that is closed while
 * in use is wiped when that use ends.
 */
internal open class WordKeys(private vararg val keys: Manager) : AutoCloseable {
    private val lock = Any()
    private var users = 0
    private var wiped = false
    @Volatile var closed = false
        private set

    fun <T> use(run: (Array<out Manager>) -> T): T {
        synchronized(lock) {
            check(!closed) { "The keys are gone." }
            users++
        }
        try {
            return run(keys)
        } finally {
            synchronized(lock) {
                users--
                wipe()
            }
        }
    }

    override fun close() = synchronized(lock) {
        closed = true
        wipe()
    }

    private fun wipe() {
        if (!closed || users > 0 || wiped) return
        wiped = true
        keys.forEach { it.close() }
    }
}

/**
 * The keys of the old and the new recovery words after a change on one network, so that the other
 * networks need no second typing. Each of those is still reviewed and approved. They stay until the
 * last of the [networks] is approved, for [LIMIT_MS] after the first approval, or until the app is
 * left or the phone locked, whichever comes first.
 */
internal class WordChange(
    old: Manager,
    new: Manager,
    private val networks: Set<ULong>,
    private val clock: () -> Long,
) : WordKeys(old, new) {
    private val until = clock() + LIMIT_MS
    private val approved = java.util.Collections.synchronizedSet(mutableSetOf<ULong>())

    /** The time until the keys must be gone, in milliseconds. Zero once every network is approved. */
    val left get() = if (closed || approved.containsAll(networks)) 0 else maxOf(0, until - clock())

    /** Whether the request goes on with this change: a network that still uses the old words. */
    fun serves(session: WalletSession, review: WalletSession.Review) = left > 0 && use { (old) -> session.signs(old, review) }

    fun approve(session: WalletSession, review: WalletSession.Review): ByteArray =
        use { (old, new) -> session.approve(review, old, new) }.also { approved += review.display.chain }

    companion object {
        const val LIMIT_MS = 10 * 60_000L
    }
}
