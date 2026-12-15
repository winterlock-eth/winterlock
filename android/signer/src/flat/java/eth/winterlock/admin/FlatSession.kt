package eth.winterlock.admin

import eth.winterlock.admin.core.FlatDisplay
import eth.winterlock.admin.core.flatBound
import eth.winterlock.admin.core.flatCreate
import eth.winterlock.admin.core.flatIdentity
import eth.winterlock.admin.core.flatRelease
import eth.winterlock.admin.core.flatReserve
import eth.winterlock.admin.core.flatReviewRequest
import java.security.MessageDigest
import java.security.SecureRandom

/** Local demo only. All plaintext state access stays inside the store's exclusive callbacks. */
internal class FlatSession(private val store: CompanionStore) {
    class StaleReview : IllegalStateException("State changed. Scan again.")

    class Review internal constructor(
        val display: FlatDisplay,
        internal val request: String,
        internal val stateHash: ByteArray,
    )

    private fun hash(state: ByteArray) = MessageDigest.getInstance("SHA-256").digest(state)

    private fun publicMaterial(state: ByteArray) = flatIdentity(state).also { check(it.size == 32) }

    /** Only the explicit setup button may create a key. Scanning never creates or resets one. */
    fun openOrCreate(): ByteArray = store.openOrCreate({
        val entropy = ByteArray(48)
        try {
            SecureRandom().nextBytes(entropy)
            flatCreate(entropy)
        } finally {
            entropy.fill(0)
        }
    }, ::publicMaterial)

    fun identity(): ByteArray = store.readOnly(::publicMaterial)

    fun bound(): Boolean = store.readOnly(::flatBound)

    fun review(request: String): Review {
        require(request.length <= 1024 && request.startsWith("WLF1:"))
        return store.readOnly { state -> Review(flatReviewRequest(state, request), request, hash(state)) }
    }

    /** Recheck under the same lock as reservation. Only release from the authenticated readback,
     * including when the request is an exact repeat and no new snapshot was necessary. */
    fun approve(review: Review): ByteArray = store.approve({ state ->
        if (!MessageDigest.isEqual(review.stateHash, hash(state))) throw StaleReview()
        flatReserve(state, review.request)
    }, { saved ->
        flatRelease(saved, review.request)
    })
}
