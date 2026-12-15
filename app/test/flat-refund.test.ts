import { describe, expect, it } from 'vitest'
import { hexToBytes, toHex, zeroAddress } from 'viem'
import { FLAT_PROOF_BYTES, FLAT_SIGNATURE_BYTES, l1StandIns, signerGas, standIns } from '../src/lib/refund-gas'
import { safeTx } from '../src/lib/safe'

describe('flat v1 reusable payment quote', () => {
  const vote = [{ owner: zeroAddress, kind: 'flat' as const }]
  const tx = safeTx({ to: zeroAddress, value: 9n, nonce: 31n })
  it('counts the actual envelope, including its proof length and raw signature', () => {
    for (const stand of [standIns, l1StandIns]) {
      const sig = hexToBytes(stand(tx, zeroAddress, vote))
      const read = (offset: number) => BigInt(toHex(sig.slice(offset, offset + 32)))
      expect(sig.length).toBe(97 + FLAT_SIGNATURE_BYTES)
      expect(read(65)).toBe(BigInt(FLAT_SIGNATURE_BYTES))
      expect(read(97 + 32)).toBe(0n)
      expect(read(97 + 96)).toBe(tx.value)
      expect(read(97 + 352)).toBe(tx.nonce)
      expect(read(97 + 384)).toBe(BigInt(FLAT_PROOF_BYTES))
    }
    expect(signerGas('flat')).toBeGreaterThan(signerGas('admin'))
  })
})
