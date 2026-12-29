import { describe, expect, it } from 'vitest'
import { hexToBytes, toHex, zeroAddress } from 'viem'
import { LEAN160_PROOF_BYTES } from '../src/lib/flat-lean160'
import {
  FLAT160_PROOF_BYTES, FLAT160_SIGNATURE_BYTES, FLAT_PROOF_BYTES, FLAT_SIGNATURE_BYTES, baseGasFor, calldataGas, l1StandIns, signerGas, standIns,
} from '../src/lib/refund-gas'
import { execCalldata, safeTx } from '../src/lib/safe'

describe('flat v1 reusable payment quote', () => {
  const vote = [{ owner: zeroAddress, kind: 'flat' as const }]
  const tx = safeTx({ to: zeroAddress, value: 9n, nonce: 31n })
  const safe = '0x1111111111111111111111111111111111111111'
  it('counts the actual envelope, including its proof length and raw signature', () => {
    for (const stand of [standIns, l1StandIns]) {
      const sig = hexToBytes(stand(tx, safe, vote))
      const read = (offset: number) => BigInt(toHex(sig.slice(offset, offset + 32)))
      expect(sig.length).toBe(97 + FLAT_SIGNATURE_BYTES)
      expect(read(65)).toBe(BigInt(FLAT_SIGNATURE_BYTES))
      expect(read(97 + 32)).toBe(0n)
      expect(read(97 + 64)).toBe(BigInt(safe))
      expect(read(97 + 128)).toBe(tx.value)
      expect(read(97 + 384)).toBe(tx.nonce)
      expect(read(97 + 416)).toBe(BigInt(FLAT_PROOF_BYTES))
    }
    expect(signerGas('flat')).toBeGreaterThan(signerGas('eoa'))
  })

  it('sizes a vote by a leanSPHINCS:160-v1 key with its longer proof', () => {
    const vote160 = [{ owner: zeroAddress, kind: 'flat160' as const }]
    expect(FLAT160_PROOF_BYTES).toBe(LEAN160_PROOF_BYTES)
    for (const stand of [standIns, l1StandIns]) {
      const sig = hexToBytes(stand(tx, safe, vote160))
      const read = (offset: number) => BigInt(toHex(sig.slice(offset, offset + 32)))
      // what the relayer's queue takes as one signature: 7,357 bytes
      expect(sig.length).toBe(97 + FLAT160_SIGNATURE_BYTES)
      expect(sig.length).toBe(7_357)
      expect(read(65)).toBe(BigInt(FLAT160_SIGNATURE_BYTES))
      expect(read(97 + 64)).toBe(BigInt(safe))
      expect(read(97 + 128)).toBe(tx.value)
      expect(read(97 + 384)).toBe(tx.nonce)
      expect(read(97 + 416)).toBe(BigInt(FLAT160_PROOF_BYTES))
      // the same envelope as a leanSPHINCS-f vote, from its row to the proof's length
      expect(toHex(sig.slice(97, 97 + 416))).toBe(toHex(hexToBytes(stand(tx, safe, vote)).slice(97, 97 + 416)))
    }
    // an incompressible stand-in for an L2's data fee, as a real proof is hashes throughout
    const l1 = hexToBytes(l1StandIns(tx, zeroAddress, vote160)).slice(97 + 448)
    expect(l1.filter(b => b === 0).length).toBeLessThan(80)
    expect(signerGas('flat160')).toBe(150_000n)
    expect(signerGas('flat')).toBe(158_000n)
  })

  it('quotes the 160 vote above the leanSPHINCS-f one by its calldata and the L2 event, though its signer costs less', () => {
    const vote160 = [{ owner: zeroAddress, kind: 'flat160' as const }]
    const refund = { ...tx, gasPrice: 1n, baseGas: 400_000n, safeTxGas: 30_000n, refundReceiver: '0x00000000000000000000000000000000000000fe' as const }
    const base = (signers: typeof vote | typeof vote160, l2: boolean) =>
      baseGasFor(refund, zeroAddress, signers, { l2, firstNonce: false, receiverSends: false, inner: 9_665n })
    const calldata = (signers: typeof vote | typeof vote160) => calldataGas(execCalldata(refund, standIns(refund, zeroAddress, signers))).standard
    const bytes = BigInt(FLAT160_PROOF_BYTES - FLAT_PROOF_BYTES)
    expect(bytes).toBe(2_152n)
    // each further byte is a nonzero stand-in byte: 16 gas, except the two length words' own change
    const more = calldata(vote160) - calldata(vote)
    expect(more).toBeGreaterThanOrEqual(16n * bytes - 64n)
    expect(more).toBeLessThanOrEqual(16n * bytes + 64n)
    // on an L1 ruleset: calldata, less the signer's 8,000 with the table's 10% margin
    expect(base(vote160, false) - base(vote, false)).toBe(more - 8_800n)
    expect(more).toBeGreaterThan(8_800n)
    // on an L2: SafeL2's event counts every byte of the calldata as well (10.5 gas each, with the margin)
    const event = base(vote160, true) - base(vote, true) - more + 8_800n
    expect(event).toBeGreaterThan(24_000n)
    expect(event).toBeLessThan(25_500n)
  })
})
