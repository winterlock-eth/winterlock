package eth.winterlock.admin

import com.google.zxing.qrcode.decoder.ErrorCorrectionLevel
import eth.winterlock.admin.core.AdminKey
import eth.winterlock.admin.core.CompanionReview
import eth.winterlock.admin.core.companionIdentity
import eth.winterlock.admin.core.newCompanion
import eth.winterlock.admin.core.newEvmCompanion
import eth.winterlock.admin.core.readRequest
import eth.winterlock.admin.core.reviewCompanion
import eth.winterlock.admin.core.reviewCompanionPair
import java.io.File
import java.nio.file.Files
import org.junit.Assert.*
import org.junit.Test

/** End to end through the APK's generated Kotlin bindings, with a temporary JVM key ring. */
class CompanionBindingsTest {
    private val reader = LumaReader()

    private fun scan(text: String): String {
        val matrix = qrMatrix(text, ErrorCorrectionLevel.M)
        val frame = ByteArray(640 * 480) { 240.toByte() }
        val scale = 4
        val width = matrix.width * scale
        assertTrue(width <= 480)
        for (y in 0 until width) for (x in 0 until width) {
            val pos = ((480 - width) / 2 + y) * 640 + (640 - width) / 2 + x
            frame[pos] = if (matrix.get(x / scale, y / scale)) 10 else 255.toByte()
        }
        val found = reader.read(frame, 640, 640, 480)!!.text
        assertEquals(text, found)
        return found
    }

    @Test
    fun companionReopensWithItsOwnVersionUnderALegacyAdmin() {
        AdminKey.fromSeed(ByteArray(16) { 1 }).use { k ->
            val ids = listOf(::newCompanion, ::newEvmCompanion).map { create ->
                val dir = Files.createTempDirectory("companion-version").toFile()
                try {
                    val ring = TestRing()
                    fun reopen() = CompanionStore(dir, ring) {}
                    val first = reopen().openOrCreate({ create(k, ByteArray(32) { 2 }) }) { companionIdentity(k, it) }
                    val again = reopen().openOrCreate({ error("Existing key must survive upgrade") }) { companionIdentity(k, it) }
                    assertEquals(first.key, again.key)
                    first.key
                } finally {
                    dir.deleteRecursively()
                }
            }
            assertNotEquals(ids[0], ids[1])
        }
    }

    @Test
    fun pairAndEnablePaymentsWithInterruptedWrites() {
        val dir = Files.createTempDirectory("first-wallet").toFile()
        val ring = TestRing()
        fun reopen() = CompanionStore(dir, ring) {}
        val log = SignedLog(File(dir, "signed.log"))
        val code = javaClass.getResourceAsStream("/companion-pair.txt")!!.bufferedReader().use { it.readText().trim() }
        try {
            AdminKey.fromSeed(ByteArray(16) { 1 }).use { k ->
                val identity = reopen().openOrCreate({ newCompanion(k, ByteArray(32) { 2 }) }) { companionIdentity(k, it) }
                fun inspect() = reopen().readOnly { reviewCompanionPair(k, log.read(), it, scan(code), ByteArray(32) { 5 }) }
                val before = ring.aliases()
                inspect().use {
                    val pairing = it.pairing()
                    assertEquals(identity.key, pairing.key)
                    assertEquals(5, pairing.checkCode.split(" ").size)
                    assertEquals(k.view().owner, pairing.owner)
                    assertEquals(1uL, pairing.number)
                    assertEquals(0uL, it.details().start)
                    assertEquals("Sepolia (11155111)", it.details().network)
                    assertFalse(it.details().repeat)
                } // cancel
                assertTrue(log.read().isEmpty())
                assertEquals(before, ring.aliases())

                // Restart after the admin write, then again between reservation and signing.
                inspect().use { r -> reopen().readOnly { log.write(r.pairingRecords(log.read(), it)) } }
                assertEquals(1, log.read().size)
                assertEquals(before, ring.aliases())
                inspect().use { r ->
                    var syncs = 0
                    val interrupted = CompanionStore(dir, ring) {
                        if (++syncs == 2) error("simulated interruption after reservation rename")
                    }
                    assertThrows(IllegalStateException::class.java) { interrupted.approvePair(r, log) }
                }
                val result = inspect().use { r ->
                    assertTrue(r.details().repeat)
                    reopen().approvePair(r, log).use { answer ->
                        repeat(answer.fragments().toInt()) {
                            assertTrue(scan(answer.nextPart()).startsWith("UR:WINTERLOCK-COMPANION-PAIRED/"))
                        }
                        answer.bytes()
                    }
                }
                assertNotEquals(before, ring.aliases())
                inspect().use { r -> reopen().approvePair(r, log).use { assertArrayEquals(result, it.bytes()) } }
                assertEquals(1, log.read().size)
            }
        } finally {
            dir.deleteRecursively()
        }
    }

    @Test
    fun fromSetupToPaymentWithCancelAndRestarts() {
        val dir = Files.createTempDirectory("testnet-journey").toFile()
        val ring = TestRing()
        fun reopen() = CompanionStore(dir, ring) {}
        val log = SignedLog(File(dir, "signed.log"))
        val k = AdminKey.fromSeed(ByteArray(16) { 1 })
        val identity = reopen().openOrCreate({ newCompanion(k, ByteArray(32) { 2 }) }) { companionIdentity(k, it) }
        assertTrue(scan(identity.qr).startsWith("UR:WINTERLOCK-COMPANION-KEY/"))
        assertTrue(scan(identity.recoveryQr).startsWith("UR:WINTERLOCK-COMPANION-RECOVER/"))
        val (pairing, enroll, send) = File(System.getProperty("fixtures"), "companion-requests.txt").readLines()
        val req = readRequest(scan(pairing))
        assertEquals(req.view().key, identity.key)
        assertEquals(req.view().owner, k.view().owner)
        val signed = k.sign(req, null)
        log.write(k.logRecords(log.read(), req, signed))
        assertTrue(k.recorded(log.read(), req, signed))
        fun review(qr: String) = reopen().readOnly { reviewCompanion(k, log.read(), it, scan(qr), ByteArray(32) { 5 }) }
        fun approve(review: CompanionReview) = review.use { r ->
            reopen().approve(r::reserve, r::signReserved).use { answer ->
                repeat(answer.fragments().toInt()) {
                    assertTrue(scan(answer.nextPart()).startsWith("UR:WINTERLOCK-COMPANION-ANSWER/"))
                }
                answer.bytes()
            }
        }
        val tree = review(enroll)
        assertNull(tree.details().transfer)
        approve(tree)
        val reserved = ring.aliases()
        review(send).use {
            assertEquals("0.01", it.details().transfer!!.amountEth)
            assertFalse(it.details().repeat)
        } // cancel
        assertEquals(reserved, ring.aliases())
        val payment = review(send)
        assertFalse(payment.details().repeat)
        val result = approve(payment)
        assertNotEquals(reserved, ring.aliases())
        val retry = review(send)
        assertTrue(retry.details().repeat)
        assertArrayEquals(result, approve(retry))
        val (personal, typed, token, call) = File(System.getProperty("fixtures"), "companion-actions.txt").readLines()
        for (code in listOf(personal, typed, token, call)) {
            val request = review(code)
            val details = request.details()
            assertFalse(details.repeat)
            when (code) {
                personal -> {
                    assertFalse(details.message!!.typed)
                    assertTrue(details.message!!.content.contains("Sign in to Winterlock test"))
                }
                typed -> {
                    assertTrue(details.message!!.typed)
                    assertTrue(details.message!!.content.contains("Hello from a test page"))
                }
                token -> {
                    assertEquals("1.5", details.transfer!!.amountUsdc)
                    assertFalse(details.transfer!!.rawCall)
                }
                call -> {
                    assertEquals("0xdeadbeef010203", details.transfer!!.calldata)
                    assertTrue(details.transfer!!.rawCall)
                }
            }
            val answer = approve(request)
            assertTrue(answer.isNotEmpty())
            review(code).use { assertTrue(it.details().repeat) }
        }
        k.close()
        dir.deleteRecursively()
    }
}
