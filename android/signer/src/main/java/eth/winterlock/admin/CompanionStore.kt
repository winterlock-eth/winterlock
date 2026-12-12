package eth.winterlock.admin

import eth.winterlock.admin.core.CompanionPairReview
import eth.winterlock.admin.core.Signed
import java.io.File
import java.io.FileOutputStream
import java.io.RandomAccessFile
import java.util.UUID
import javax.crypto.Cipher
import javax.crypto.SecretKey
import javax.crypto.spec.GCMParameterSpec

/** Android Keystore on the phone. Tests supply a disposable key ring. */
internal interface SealingKeys {
    fun aliases(): Set<String>
    fun create(alias: String): SecretKey
    fun load(alias: String): SecretKey
    fun delete(alias: String)
}

/**
 * One transaction key, its tree salts and its complete use history form one authenticated file.
 * A new snapshot uses a new Keystore alias. No signature leaves this class until the file and
 * directory are synced, authenticated plaintext matches, and the previous alias has gone.
 * A file-only rollback then cannot open. This cannot defend against a compromised OS or rollback
 * of the entire device including its Keystore.
 */
internal class CompanionStore(
    dir: File,
    private val keys: SealingKeys,
    private val syncDir: (File) -> Unit,
) {
    private val file = File(dir, "testnet-signer.v1")
    private val next = File(dir, "testnet-signer.new")
    private val lock = File(dir, "testnet-signer.lock")

    private companion object {
        val monitor = Any()
        const val NAME = 36 // UUID, ASCII
        const val IV = 12
        const val MAX = 8 * 1024 * 1024
    }

    private fun <T> exclusive(block: () -> T): T = synchronized(monitor) {
        RandomAccessFile(lock, "rw").use { f -> f.channel.lock().use { block() } }
    }

    /** Explicit setup only. Missing ciphertext with a surviving alias is damage, never a reset. */
    fun <T> openOrCreate(create: () -> ByteArray, view: (ByteArray) -> T): T = exclusive {
        if (!file.exists()) {
            check(keys.aliases().isEmpty()) { "The phone's companion state is missing. Do not restore an older copy." }
            withBytes(create()) { save(it) }
        }
        withBytes(read(), view)
    }

    fun <T> readOnly(view: (ByteArray) -> T): T = exclusive { withBytes(read(), view) }

    /** Keep the lock across both writes. An interruption can leave an admin answer on its
     * own. Rescanning that pairing reuses the saved answer and completes the certificate. */
    fun approvePair(review: CompanionPairReview, log: SignedLog): Signed = approve(
        { current ->
            val records = review.pairingRecords(log.read(), current)
            if (records.isNotEmpty()) log.write(records)
            review.reserve(log.read(), current)
        },
        { committed -> review.signReserved(log.read(), committed) },
    )

    /** reserve checks that nothing changed while the person reviewed the request. */
    fun <T> approve(reserve: (ByteArray) -> ByteArray, sign: (ByteArray) -> T): T = exclusive {
        withBytes(read()) { old ->
            withBytes(reserve(old)) { updated ->
                if (!updated.contentEquals(old)) save(updated)
                withBytes(read()) { back ->
                    check(updated.contentEquals(back)) { "The phone could not confirm the reservation." }
                    sign(back)
                }
            }
        }
    }

    private fun <T> withBytes(bytes: ByteArray, block: (ByteArray) -> T): T =
        try { block(bytes) } finally { bytes.fill(0) }

    private fun decrypt(): Pair<String, ByteArray> {
        check(file.length() in (NAME + IV + 16L)..(MAX + NAME + IV + 16L)) { "Missing or damaged companion state. No signature was made." }
        val bytes = file.readBytes()
        val name = bytes.copyOfRange(0, NAME)
        val alias = name.toString(Charsets.US_ASCII)
        check(UUID.fromString(alias).toString() == alias && alias in keys.aliases()) { "Missing or retired companion key. Do not restore an older copy." }
        val cipher = Cipher.getInstance("AES/GCM/NoPadding")
        cipher.init(Cipher.DECRYPT_MODE, keys.load(alias), GCMParameterSpec(128, bytes, NAME, IV))
        cipher.updateAAD(name)
        return alias to cipher.doFinal(bytes, NAME + IV, bytes.size - NAME - IV)
    }

    private fun retireOthers(alias: String) {
        for (old in keys.aliases() - alias) keys.delete(old)
        check(keys.aliases() == setOf(alias)) { "The phone could not retire its old storage key." }
    }

    private fun read(): ByteArray {
        val (alias, bytes) = decrypt()
        return try {
            // A crash before retirement can leave two keys. The authenticated file tells us
            // which one won the rename. Neither snapshot could have released a new signature yet.
            syncDir(file.parentFile!!)
            retireOthers(alias)
            bytes
        } catch (e: Throwable) {
            bytes.fill(0)
            throw e
        }
    }

    private fun save(plain: ByteArray) {
        check(plain.size in 1..MAX) { "Companion storage limit reached. No signature was made." }
        val alias = UUID.randomUUID().toString()
        val name = alias.toByteArray(Charsets.US_ASCII)
        var renamed = false
        try {
            val cipher = Cipher.getInstance("AES/GCM/NoPadding")
            cipher.init(Cipher.ENCRYPT_MODE, keys.create(alias))
            check(cipher.iv.size == IV)
            cipher.updateAAD(name)
            val sealed = cipher.doFinal(plain)
            FileOutputStream(next).use { out ->
                out.write(name)
                out.write(cipher.iv)
                out.write(sealed)
                out.fd.sync()
            }
            check(next.renameTo(file)) { "Could not commit the companion reservation." }
            renamed = true
            syncDir(file.parentFile!!)
            val (written, back) = decrypt()
            withBytes(back) { check(written == alias && plain.contentEquals(it)) { "Companion storage verification failed." } }
            retireOthers(alias)
        } finally {
            next.delete()
            if (!renamed && alias in keys.aliases()) keys.delete(alias)
        }
    }
}
