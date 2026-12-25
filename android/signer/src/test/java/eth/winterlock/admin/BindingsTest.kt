package eth.winterlock.admin

import eth.winterlock.admin.core.InputException
import eth.winterlock.admin.core.diagnosticCode
import eth.winterlock.admin.core.seedOfSeedQr
import eth.winterlock.admin.core.seedOfWords
import eth.winterlock.admin.core.wordMatches
import eth.winterlock.admin.core.wordsOfSeed
import eth.winterlock.admin.core.wordsStarting
import java.io.File
import org.junit.Assert.*
import org.junit.Test

/** Only public test data passes through the generated JNA bridge. */
class BindingsTest {
    @Test
    fun words() {
        val seed = ByteArray(16) { 0x9e.toByte() }
        val words = wordsOfSeed(seed)
        assertEquals(12, words.size)
        assertArrayEquals(seed, seedOfWords(words.joinToString(" ")))
        assertTrue(wordMatches(words, 5u, words[4].take(4).uppercase()))
        assertEquals(listOf("zone", "zoo"), wordsStarting("zo", 5u))
        assertArrayEquals(ByteArray(16), seedOfSeedQr("0000".repeat(11) + "0003"))
        val long = ByteArray(32) { 0x9e.toByte() }
        assertEquals(24, wordsOfSeed(long).size)
        assertArrayEquals(long, seedOfWords(wordsOfSeed(long).joinToString(" ")))
        val e = assertThrows(InputException.Words::class.java) { seedOfWords("abandon abandon") }
        assertTrue(e.message!!.contains("12 words"))
        assertThrows(InputException.Words::class.java) { seedOfSeedQr("0000".repeat(12)) }
    }

    @Test
    fun publicSampleMatchesTheQrTool() {
        val sample = File(System.getProperty("fixtures"), "diagnostic.txt").readText().trim()
        assertEquals(sample, diagnosticCode())
    }
}
