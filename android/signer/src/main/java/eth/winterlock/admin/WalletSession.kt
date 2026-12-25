package eth.winterlock.admin

import eth.winterlock.admin.core.Manager
import eth.winterlock.admin.core.WalletAbout
import eth.winterlock.admin.core.WalletReview
import eth.winterlock.admin.core.guardianCreate
import eth.winterlock.admin.core.walletAbout
import eth.winterlock.admin.core.walletCheck
import eth.winterlock.admin.core.walletCreate
import eth.winterlock.admin.core.walletReserve
import eth.winterlock.admin.core.walletReview
import eth.winterlock.admin.core.walletSetupCode
import eth.winterlock.admin.core.walletSign
import eth.winterlock.admin.core.walletUnlocks
import java.security.MessageDigest
import java.security.SecureRandom

/**
 * One wallet in one sealed store: the manager keys' public halves, the payment keys and what each
 * signed. A guardian's phone holds one guardian key in its place. The recovery words are never
 * stored. An approval is recorded and read back before it is signed, and only if nothing changed
 * since its review.
 */
internal class WalletSession(
    private val store: CompanionStore,
    private val clock: () -> Long = System::currentTimeMillis,
) {
    class WrongWords : IllegalStateException("These words belong to a different wallet.")
    class StaleReview : IllegalStateException("State changed. Scan again.")

    class Review internal constructor(
        val display: WalletReview,
        internal val request: ByteArray,
        internal val stateHash: ByteArray,
    )

    private fun hash(state: ByteArray) = MessageDigest.getInstance("SHA-256").digest(state)

    private fun now() = (clock() / 1000).toULong()

    fun exists() = store.hasState()

    /** New or restored words. Refuses when this phone already has a wallet. */
    fun create(manager: Manager) {
        check(!exists()) { "This phone already has a wallet." }
        store.openOrCreate({ walletCreate(manager) }, ::walletCheck)
    }

    /** A guardian's phone: one key for someone else's wallet, no words and no wallet of its own. */
    fun createGuardian() {
        check(!exists()) { "This phone already has a wallet." }
        val fresh = ByteArray(32)
        try {
            SecureRandom().nextBytes(fresh)
            store.openOrCreate({ guardianCreate(fresh) }, ::walletCheck)
        } finally {
            fresh.fill(0)
        }
    }

    fun setupCode(): ByteArray = store.readOnly(::walletSetupCode)

    fun about(): WalletAbout = store.readOnly(::walletAbout)

    fun review(request: ByteArray): Review = store.readOnly { state ->
        Review(walletReview(state, request, now()), request, hash(state))
    }

    /** [next] is the key of the new words, only for a request that changes the recovery words. */
    fun approve(review: Review, manager: Manager?, next: Manager? = null): ByteArray = store.approve({ state ->
        if (!MessageDigest.isEqual(review.stateHash, hash(state))) throw StaleReview()
        if (review.display.needsWords && !walletUnlocks(state, checkNotNull(manager))) throw WrongWords()
        val fresh = ByteArray(32)
        try {
            SecureRandom().nextBytes(fresh)
            walletReserve(state, review.request, now(), manager, fresh, next)
        } finally {
            fresh.fill(0)
        }
    }, { saved -> walletSign(saved, review.request, now(), manager, next) })
}
