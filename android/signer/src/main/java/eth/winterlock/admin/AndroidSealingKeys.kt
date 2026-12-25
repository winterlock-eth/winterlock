package eth.winterlock.admin

import android.security.keystore.KeyGenParameterSpec
import android.security.keystore.KeyProperties
import java.security.KeyStore
import javax.crypto.KeyGenerator
import javax.crypto.SecretKey

/** Only this app's testnet aliases. Android controls whether a key uses secure hardware. */
internal class AndroidSealingKeys private constructor(private val prefix: String) : SealingKeys {
    constructor() : this("winterlock.testnet.v1.")

    companion object {
        fun signer() = AndroidSealingKeys("winterlock.signer.v1.")
        // Keep the first rehearsal's unpaired D6 tree isolated on an APK update.
        fun flatPrototype() = AndroidSealingKeys("winterlock.flat.lab.v2.")
        fun flatManager() = AndroidSealingKeys("winterlock.flat.manager.v1.")
        // Tests must never discover, retire or reuse aliases for wallet data.
        fun upgradeFixture() = AndroidSealingKeys("winterlock.upgrade.fixture.")
    }
    private val store = KeyStore.getInstance("AndroidKeyStore").apply { load(null) }

    override fun aliases(): Set<String> = store.aliases().asSequence()
        .filter { it.startsWith(prefix) }.map { it.removePrefix(prefix) }.toSet()

    @Suppress("DEPRECATION") // The app supports API 23.
    override fun create(alias: String): SecretKey {
        val generator = KeyGenerator.getInstance(KeyProperties.KEY_ALGORITHM_AES, "AndroidKeyStore")
        generator.init(
            KeyGenParameterSpec.Builder(prefix + alias, KeyProperties.PURPOSE_ENCRYPT or KeyProperties.PURPOSE_DECRYPT)
                .setBlockModes(KeyProperties.BLOCK_MODE_GCM)
                .setEncryptionPaddings(KeyProperties.ENCRYPTION_PADDING_NONE)
                .setKeySize(256)
                .setUserAuthenticationRequired(true)
                .setUserAuthenticationValidityDurationSeconds(900)
                .build()
        )
        return generator.generateKey()
    }

    override fun load(alias: String): SecretKey = store.getKey(prefix + alias, null) as SecretKey
    override fun delete(alias: String) = store.deleteEntry(prefix + alias)
}
