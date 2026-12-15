// Safe's gas refund's table (refund-gas.ts, which the relayer quotes from): reading Safe's
// simulation from its revert, the calldata gas, the stand-ins for the signatures, baseGas from the
// gas table, and the ETH a transaction sends.
// contracts/test/integration/SafeRefundGas.t.sol checks the gas table against measured transactions.

import { brotliCompressSync, constants, deflateRawSync } from 'node:zlib'
import { type Hex, concat, encodeAbiParameters, getAddress, hexToBytes, padHex, size } from 'viem'
import { describe, expect, it } from 'vitest'
import { FLAT_SIGNATURE_BYTES, GAS, MARGIN_PERCENT, baseGasFor, calldataGas, decodeSimulation, ethOut, incompressible, l1StandIns, standIns } from '../src/lib/refund-gas'
import { batchTx, contractSignature, execCalldata, pack, safeTx } from '../src/lib/safe'

const SAFE = getAddress('0x68521c87Cb9B4F5F59316568a0A8b6B14fF46c0B')
const OWNER = getAddress('0x84B09d93781EB6400d705278be0eaD9b0B937BB3')
const OTHER = getAddress('0x71Cbe81f65D5A2c5439aD55e6c053182cc3fdFCa')
const GAS_ACCOUNT = getAddress('0x1FD721fE2C564fFcf6Ef60ac7514fca1FeA056A2')
const TO = getAddress('0x00000000000000000000000000000000000000b0')

/** simulateAndRevert's revert data: [delegatecall success][length][simulate's return] */
const reverted = (ok: bigint, estimate: bigint, success: boolean): Hex => {
  const ret = encodeAbiParameters([{ type: 'uint256' }, { type: 'bool' }, { type: 'bytes' }], [estimate, success, '0x'])
  return concat([padHex(`0x${ok.toString(16)}`, { size: 32 }), padHex(`0x${size(ret).toString(16)}`, { size: 32 }), ret])
}

const refundTx = (fields: Partial<Parameters<typeof safeTx>[0]> = {}) =>
  safeTx({ to: TO, value: 10n ** 15n, nonce: 7n, safeTxGas: 41_000n, baseGas: 300_000n, gasPrice: 3_000_000_000n, refundReceiver: GAS_ACCOUNT, ...fields })

describe('reading Safe’s simulation', () => {
  it('takes the estimate and the call’s success from the revert', () => {
    expect(decodeSimulation(reverted(1n, 31_337n, true))).toEqual({ estimate: 31_337n, success: true })
    expect(decodeSimulation(reverted(1n, 9_694n, false))).toEqual({ estimate: 9_694n, success: false })
  })

  it('refuses a delegatecall that failed, or data too short', () => {
    expect(decodeSimulation(reverted(0n, 31_337n, true))).toBeNull()
    expect(decodeSimulation('0x00')).toBeNull()
  })
})

describe('the calldata', () => {
  it('counts zero and other bytes as the chain charges them', () => {
    expect(calldataGas('0x0001ff')).toEqual({ standard: 36n, tokens: 9n })
  })

  it('stands in for an flat member signature with one of the same size', () => {
    const tx = refundTx()
    const real = contractSignature(OWNER, new Uint8Array(FLAT_SIGNATURE_BYTES).fill(7))
    const parsed = { owner: OWNER, data: new Uint8Array(FLAT_SIGNATURE_BYTES).fill(7), contract: true }
    expect(size(real)).toBe(97 + 5_076)
    expect(size(standIns(tx, SAFE, [{ owner: OWNER, kind: 'flat' }]))).toBe(size(pack([parsed])))
    expect(size(standIns(tx, SAFE, [{ owner: OWNER, kind: 'flat' }, { owner: OTHER, kind: 'eoa' }]))).toBe(size(pack([parsed])) + 65)
  })

})

describe('the stand-ins for an L2’s data fee', () => {
  const brotli = (b: Uint8Array) => brotliCompressSync(b, { params: { [constants.BROTLI_PARAM_QUALITY]: 11 } }).length
  const zlib = (b: Uint8Array) => deflateRawSync(b, { level: 9 }).length
  const signers = [{ owner: OWNER, kind: 'flat' as const }, { owner: OTHER, kind: 'eoa' as const }]

  it('fill the reusable proof with bytes that don’t compress', () => {
    const raw = incompressible(FLAT_SIGNATURE_BYTES - 416, 0)
    expect(brotli(raw)).toBeGreaterThanOrEqual(0.95 * raw.length)
    expect(zlib(raw)).toBeGreaterThanOrEqual(0.95 * raw.length)
    // the calldata stand-ins' filler does compress: that is why these exist
    const periodic = hexToBytes(standIns(refundTx(), SAFE, [{ owner: OWNER, kind: 'flat' }])).slice(97 + 416)
    expect(brotli(periodic)).toBeLessThan(0.5 * periodic.length)
  })

  it('are of the same size as the calldata stand-ins, with the same header and SafeTx words', () => {
    const tx = refundTx()
    const a = standIns(tx, SAFE, signers)
    const b = l1StandIns(tx, SAFE, signers)
    expect(size(b)).toBe(size(a))
    // the static parts (an owner sorts first here), the length word, flat member's 416 bytes of words
    const head = 2 + 2 * (65 + 65 + 32 + 416)
    expect(b.slice(0, 2 + 2 * 65)).not.toBe(a.slice(0, 2 + 2 * 65))
    expect(b.slice(2 + 2 * 65, head)).toBe(a.slice(2 + 2 * 65, head))
    expect(b.slice(head)).not.toBe(a.slice(head))
    // an owner's ECDSA stand-in ends in v = 27, as an eth_sign-free signature does
    const eoa = BigInt(OTHER) < BigInt(OWNER) ? b.slice(2, 2 + 2 * 65) : b.slice(2 + 2 * 65, 2 + 2 * 130)
    expect(eoa.slice(-2)).toBe('1b')
  })

  it('are the same on every run, and differ per signer', () => {
    const tx = refundTx()
    expect(l1StandIns(tx, SAFE, signers)).toBe(l1StandIns(tx, SAFE, signers))
    expect(incompressible(100, 0)).toEqual(incompressible(100, 0))
    expect(incompressible(100, 0)).not.toEqual(incompressible(100, 1))
    expect(incompressible(33, 0)).toEqual(incompressible(100, 0).slice(0, 33))
  })

})

describe('baseGas', () => {
  const one = [{ owner: OWNER, kind: 'flat' as const }]
  const plain = { l2: false, firstNonce: false, receiverSends: true, inner: 9_694n }
  const withMargin = (x: bigint) => x + (x * MARGIN_PERCENT) / 100n

  it('is intrinsic gas, the calldata, and the table’s execution with the margin', () => {
    const tx = refundTx()
    const { standard } = calldataGas(execCalldata(tx, standIns(tx, SAFE, one)))
    const signer = 180_000n
    expect(baseGasFor(tx, SAFE, one, plain)).toBe(21_000n + standard + withMargin(GAS.safe + signer))
  })

  it('adds SafeL2’s event, the first nonce, and a receiver that doesn’t send it', () => {
    const tx = refundTx()
    const base = baseGasFor(tx, SAFE, one, plain)
    const cd = size(execCalldata(tx, standIns(tx, SAFE, one)))
    expect(baseGasFor(tx, SAFE, one, { ...plain, l2: true }) - base).toBeGreaterThanOrEqual(GAS.l2 + (GAS.l2PerTwoBytes * BigInt(cd)) / 2n)
    expect(baseGasFor(tx, SAFE, one, { ...plain, firstNonce: true }) - base).toBeGreaterThanOrEqual(GAS.firstNonce)
    expect(baseGasFor(tx, SAFE, one, { ...plain, receiverSends: false }) - base).toBeGreaterThanOrEqual(GAS.coldReceiver)
  })

  it('adds a refund in a token, and a receiver that starts at zero (the relayer’s; the app refunds in ETH)', () => {
    const tx = refundTx()
    const inToken = { ...tx, gasToken: OTHER }
    const base = baseGasFor(tx, SAFE, one, plain)
    const token = baseGasFor(inToken, SAFE, one, plain)
    expect(token - base).toBeGreaterThanOrEqual(GAS.tokenRefund)
    expect(baseGasFor(tx, SAFE, one, { ...plain, receiverEmpty: true }) - base).toBeGreaterThanOrEqual(GAS.newReceiverEth)
    expect(baseGasFor(inToken, SAFE, one, { ...plain, receiverEmpty: true }) - token).toBeGreaterThanOrEqual(GAS.newReceiverToken)
  })

  it('counts each signer', () => {
    const tx = refundTx()
    const two = baseGasFor(tx, SAFE, [...one, { owner: OTHER, kind: 'flat' }], plain)
    expect(two - baseGasFor(tx, SAFE, one, plain)).toBeGreaterThan(withMargin(180_000n))
    const eoa = baseGasFor(tx, SAFE, [...one, { owner: OTHER, kind: 'eoa' }], plain)
    expect(eoa - baseGasFor(tx, SAFE, one, plain)).toBeLessThan(15_000n)
  })

  it('pays at least EIP-7623’s floor for calldata that costs more than the execution', () => {
    const tx = refundTx({ data: `0x${'ff'.repeat(60_000)}` as Hex, value: 0n })
    const { tokens } = calldataGas(execCalldata(tx, standIns(tx, SAFE, one)))
    expect(baseGasFor(tx, SAFE, one, plain)).toBe(21_000n + 10n * tokens - plain.inner)
  })
})

describe('what the Safe sends', () => {
  it('counts a batch’s calls’ ETH', () => {
    expect(ethOut(refundTx())).toBe(10n ** 15n)
    const batch = batchTx(
      [
        { to: TO, value: 5n, data: '0x' },
        { to: OTHER, value: 7n, data: '0x' },
      ],
      1n,
    )
    expect(ethOut(batch)).toBe(12n)
  })
})
