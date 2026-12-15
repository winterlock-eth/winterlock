package eth.winterlock.admin

import eth.winterlock.admin.core.FlatDisplay
import eth.winterlock.admin.core.ManagerDisplay
import eth.winterlock.admin.core.flatBound
import eth.winterlock.admin.core.flatCreate
import eth.winterlock.admin.core.flatIdentity
import eth.winterlock.admin.core.flatRelease
import eth.winterlock.admin.core.flatReserve
import eth.winterlock.admin.core.flatReviewRequest
import eth.winterlock.admin.core.managerPublic
import eth.winterlock.admin.core.managerReview
import eth.winterlock.admin.core.managerSign
import java.security.MessageDigest
import java.security.SecureRandom

/**
 * Like the old Signer, the phone keeps a manager log but never stores the words.
 * The encrypted transaction key and its use history live in a different store.
 * Always lock the manager first when both are needed.
 */
internal class FlatSession(private val store: CompanionStore, private val manager: CompanionStore) {
    class WrongManager : IllegalStateException("These words belong to a different manager.")
    class StaleReview : IllegalStateException("State changed. Scan again.")

    class Review internal constructor(
        val display: FlatDisplay,
        internal val request: String,
        internal val stateHash: ByteArray,
    )

    class Pairing internal constructor(
        val display: ManagerDisplay,
        val repeat: Boolean,
        internal val request: String,
        internal val stateHash: ByteArray,
    )

    private companion object {
        const val COLD = 0x43
        const val HOT = 0x48
        const val SETUP = 65 // profile, manager public key, phone tree commitment or zeros
        const val PAIRED = SETUP + 64 // one configure and one direct grant digest
    }

    private fun hash(state: ByteArray) = MessageDigest.getInstance("SHA-256").digest(state)

    private fun newTree(): ByteArray {
        check(!store.hasState()) { "A signing tree already exists." }
        return store.openOrCreate({
            val entropy = ByteArray(48)
            try {
                SecureRandom().nextBytes(entropy)
                flatCreate(entropy)
            } finally {
                entropy.fill(0)
            }
        }, ::flatIdentity)
    }

    private fun ByteArray.isCold(): Boolean {
        check(size == SETUP || size == PAIRED)
        check(this[0].toInt() == COLD || (this[0].toInt() == HOT && sliceArray(33 until SETUP).all { it == 0.toByte() }))
        return this[0].toInt() == COLD
    }

    private fun ByteArray.publicKey() = copyOfRange(1, 33)

    private fun ByteArray.localTree(): ByteArray {
        if (!isCold()) return byteArrayOf()
        val actual = store.readOnly(::flatIdentity)
        check(actual.contentEquals(copyOfRange(33, SETUP)))
        return actual
    }

    fun hasManager() = manager.hasState()

    fun create(seed: ByteArray, cold: Boolean): ByteArray {
        val pub = managerPublic(seed)
        check(pub.size == 32 && !hasManager() && !store.hasState())
        return manager.openOrCreate({
            val profile = if (cold) COLD else HOT
            byteArrayOf(profile.toByte()) + pub + if (cold) newTree() else ByteArray(32)
        }) { back ->
            check(back.size == SETUP && back.isCold() == cold && pub.contentEquals(back.publicKey()))
            back.copyOf()
        }
    }

    fun open(seed: ByteArray): ByteArray = manager.readOnly { saved ->
        if (!managerPublic(seed).contentEquals(saved.publicKey())) throw WrongManager()
        saved.localTree()
        saved.copyOf(SETUP)
    }

    fun cold() = manager.readOnly { it.isCold() }
    fun paired() = manager.readOnly { it.size == PAIRED && (!it.isCold() || store.readOnly(::flatBound)) }

    private fun checked(state: ByteArray, request: String): ManagerDisplay {
        val d = managerReview(state.publicKey(), state.localTree(), request)
        check(d.cold == state.isCold() && d.records.size == 64)
        if (state.size == PAIRED) check(state.copyOfRange(SETUP, PAIRED).contentEquals(d.records)) {
            "Only the original pairing can be repeated."
        }
        return d
    }

    fun pairing(request: String): Pairing {
        require(request.length <= 1024 && request.startsWith("WLF2:P:"))
        return manager.readOnly { state -> Pairing(checked(state, request), state.size == PAIRED, request, hash(state)) }
    }

    /** Pin both operations before producing either proof. On interruption the same
     * request finishes the local tree binding and reuses the recorded digests. */
    fun pair(approval: Pairing, seed: ByteArray): ByteArray = manager.approve({ state ->
        if (!MessageDigest.isEqual(approval.stateHash, hash(state))) throw StaleReview()
        if (!managerPublic(seed).contentEquals(state.publicKey())) throw WrongManager()
        val display = checked(state, approval.request)
        state.copyOf(SETUP) + display.records
    }, { saved ->
        val display = checked(saved, approval.request)
        if (display.cold) {
            val bound = store.approve({ flatReserve(it, display.binding) }, { flatRelease(it, display.binding) })
            check(display.registration == "0x" + bound.joinToString("") { "%02x".format(it) })
        }
        managerSign(seed, saved.localTree(), approval.request, saved.copyOfRange(SETUP, PAIRED))
    })

    private fun <T> withPhoneTree(block: () -> T): T = manager.readOnly { state ->
        check(state.isCold() && state.size == PAIRED)
        state.localTree()
        block()
    }

    fun review(request: String): Review {
        require(request.length <= 1024 && request.startsWith("WLF1:T:"))
        return withPhoneTree {
            store.readOnly { state -> Review(flatReviewRequest(state, request), request, hash(state)) }
        }
    }

    fun approve(review: Review): ByteArray = withPhoneTree {
        store.approve({ state ->
            if (!MessageDigest.isEqual(review.stateHash, hash(state))) throw StaleReview()
            flatReserve(state, review.request)
        }, { saved -> flatRelease(saved, review.request) })
    }
}
