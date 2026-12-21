package eth.winterlock.admin

import eth.winterlock.admin.core.Manager
import eth.winterlock.admin.core.WalletReview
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
 * One wallet in one sealed store: the manager's public key, the payment keys and what each signed.
 * The recovery words are never stored. An approval is recorded and read back before it is signed,
 * and only if nothing changed since its review.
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

    fun setupCode(): ByteArray = store.readOnly(::walletSetupCode)

    fun review(request: ByteArray): Review = store.readOnly { state ->
        Review(walletReview(state, request, now()), request, hash(state))
    }

    fun approve(review: Review, manager: Manager?): ByteArray = store.approve({ state ->
        if (!MessageDigest.isEqual(review.stateHash, hash(state))) throw StaleReview()
        if (review.display.needsWords && !walletUnlocks(state, checkNotNull(manager))) throw WrongWords()
        val fresh = ByteArray(32)
        try {
            SecureRandom().nextBytes(fresh)
            walletReserve(state, review.request, now(), manager, fresh)
        } finally {
            fresh.fill(0)
        }
    }, { saved -> walletSign(saved, review.request, now(), manager) })
}
