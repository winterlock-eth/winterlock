// The gas part of Safe's refund (refund.ts): the gas table, the calldata, and baseGas, with no
// chain access, so that Node can use it without the app's browser side (the relayer's quote).
//
// baseGas pays for everything in a Safe transaction besides its inner call: intrinsic gas, the
// calldata of execTransaction, counted exactly with stand-ins of the signatures of the right size,
// and the execution from the gas table below, with a margin. The table is measured in
// contracts/test/integration/SafeRefundGas.t.sol, which also checks that baseGasFor's estimate
// covers each measured transaction, by at most 15% more.

import { type Address, decodeAbiParameters, encodeAbiParameters, encodePacked, hexToBytes, keccak256, size } from 'viem'
import type { Hex } from './db'
import { batchCalls, execCalldata, pack, type SafeTx } from './safe'

/**
 * Gas of a Safe transaction besides its inner call, without intrinsic gas and calldata, measured
 * with Safe v1.4.1 (v1.5.0 uses a little less) on the Prague schedule (SafeRefundGas.t.sol;
 * 2026-12-08). A refund in ETH to the account that sends the
 * transaction.
 */
export const GAS = {
  safe: 31_500n,
  /** an owner's ECDSA signature */
  eoa: 6_100n,
  /** the Safe's first transaction: its nonce goes from zero to one */
  firstNonce: 17_100n,
  /** a refund receiver that isn't the transaction's sender, cold */
  coldReceiver: 2_600n,
  /** a refund in a token rather than in ETH, to a receiver that isn't the sender and holds the
   * token: USDC's FiatToken v2.2 behind its proxy, cold (+17,391 on a fork of Sepolia on Osaka,
   * relayer/test/fork.test.ts); a plain ERC-20 costs less (SafeRefundGas.t.sol) */
  tokenRefund: 17_400n,
  /** a refund receiver that starts at zero: its token balance a new storage value, or, in ETH, an
   * empty account (EIP-161) that the refund creates. Prague's and Osaka's prices: Sepolia's
   * Glamsterdam charges several times more for new state (relayer/src/config.ts, SEPOLIA_RULES) */
  newReceiverToken: 17_100n,
  newReceiverEth: 25_000n,
  /** SafeL2's SafeMultiSigTransaction event: a fixed part, and 10.5 per byte of calldata */
  l2: 2_400n,
  l2PerTwoBytes: 21n,
}

/** The margin on the execution part of baseGas, in percent: for a chain that prices gas otherwise
 * (Sepolia's Glamsterdam) and for signers the table doesn't know. */
export const MARGIN_PERCENT = 10n

export interface RefundFields {
  safeTxGas: bigint
  baseGas: bigint
  gasPrice: bigint
  gasToken: Address
  refundReceiver: Address
}

// Flat v1 quotes assume a reusable vote with no trailing history: by a leanSPHINCS-f key ('flat'),
// or by a key of the experimental leanSPHINCS:160-v1 profile ('flat160'), whose proof is the
// 40-byte public key and the 6,772-byte signature. Other verifier profiles and optional policies
// need a separate measurement.
export const FLAT_PROOF_BYTES = 4_660
export const FLAT_SIGNATURE_BYTES = 14 * 32 + FLAT_PROOF_BYTES
export const FLAT160_PROOF_BYTES = 6_812
export const FLAT160_SIGNATURE_BYTES = 14 * 32 + FLAT160_PROOF_BYTES

/** 'flat160' costs more than 'flat' in every part of the table: calldata, SafeL2's event and the
 * signer. So where a flat owner's key type isn't known, 'flat160' is the costlier of the two. */
export type SignerKind = 'flat' | 'flat160' | 'eoa' | 'contract'

/** simulateAndRevert's revert: [delegatecall success][length][SimulateTxAccessor's return]. */
export function decodeSimulation(raw: Hex): { estimate: bigint; success: boolean } | null {
  const b = hexToBytes(raw)
  if (b.length < 64 + 96 || BigInt(bytesHex(b.slice(0, 32))) !== 1n) return null
  const n = Number(BigInt(bytesHex(b.slice(32, 64))))
  if (b.length < 64 + n) return null
  try {
    const [estimate, success] = decodeAbiParameters([{ type: 'uint256' }, { type: 'bool' }, { type: 'bytes' }], bytesHex(b.slice(64, 64 + n)))
    return { estimate, success }
  } catch {
    return null
  }
}

const bytesHex = (b: Uint8Array): Hex => `0x${Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('')}` as Hex

/** Standard calldata gas (4 per zero byte, 16 per other) and EIP-7623's floor tokens. */
export function calldataGas(data: Hex): { standard: bigint; tokens: bigint } {
  const b = hexToBytes(data)
  let zeros = 0n
  for (const x of b) if (x === 0) zeros++
  const others = BigInt(b.length) - zeros
  return { standard: 4n * zeros + 16n * others, tokens: zeros + 4n * others }
}

function signatureStandIns(tx: SafeTx, safe: Address, signers: { owner: Address; kind: SignerKind }[], fill: (n: number, seed: number) => Uint8Array): Hex {
  const words = hexToBytes(
    encodeAbiParameters(
      [{ type: 'address' }, { type: 'uint256' }, { type: 'bytes32' }, { type: 'uint8' }, { type: 'uint256' }, { type: 'uint256' }, { type: 'uint256' }, { type: 'address' }, { type: 'address' }, { type: 'uint256' }],
      [tx.to, tx.value, keccak256(tx.data), tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, tx.refundReceiver, tx.nonce],
    ),
  )
  return pack(
    signers.map((s, i) => {
      if (s.kind === 'eoa') return { owner: s.owner, data: fill(65, i), contract: false }
      // Use the full leanSPHINCS-f proof size as a placeholder for unknown contracts.
      // row, kind 0, the Safe, SafeTx words, proof length, raw proof
      const proof = s.kind === 'flat160' ? FLAT160_PROOF_BYTES : FLAT_PROOF_BYTES
      const data = new Uint8Array(14 * 32 + proof)
      data.fill(0xff, 16, 32)
      data.set(hexToBytes(safe), 76)
      data.set(words, 96)
      data.set(hexToBytes(encodeAbiParameters([{ type: 'uint256' }], [BigInt(proof)])), 416)
      data.set(fill(proof, i), 448)
      return { owner: s.owner, data, contract: true }
    }),
  )
}

/** A stand-in for each signer's signature, for calldata gas: of its size and its zero bytes, with
 * pseudo-random bytes that are never zero for the rest. Its bytes repeat, so it compresses far
 * better than a real signature: never price an L2's data fee with it (l1StandIns). */
export function standIns(tx: SafeTx, safe: Address, signers: { owner: Address; kind: SignerKind }[]): Hex {
  const filler = (n: number, seed: number) => Uint8Array.from({ length: n }, (_, i) => ((i * 131 + seed * 17) % 255) + 1)
  return signatureStandIns(tx, safe, signers, filler)
}

/** n bytes of keccak256 in counter mode, under `seed`: as incompressible as a one-time signature's
 * hashes, and the same on every run. */
export function incompressible(n: number, seed: number): Uint8Array {
  const out = new Uint8Array(n)
  for (let k = 0; 32 * k < n; k++) {
    const block = keccak256(encodePacked(['string', 'uint32', 'uint32'], ['Winterlock.l1-stand-in', seed, k]), 'bytes')
    out.set(block.subarray(0, Math.min(32, n - 32 * k)), 32 * k)
  }
  return out
}

/**
 * Stand-ins for pricing an L2's L1 data fee: of the same size and with the same header words as
 * standIns, and incompressible bytes where the real signature has its one-time signature and path
 * (an owner's ECDSA signature: r and s, then v). An L2 prices its L1 data after compression
 * (Arbitrum: brotli; the OP Stack since Fjord: FastLZ), and the periodic filler of standIns is priced
 * at 34–40% of the real calldata's fee (Arbitrum One, OP Mainnet and Base, 2026-12-11). For calldata gas keep standIns: these have the
 * zero bytes of random data, about one in 256.
 */
export function l1StandIns(tx: SafeTx, safe: Address, signers: { owner: Address; kind: SignerKind }[]): Hex {
  const fill = (n: number, seed: number) => {
    const b = incompressible(n, seed)
    if (n === 65) b[64] = 27
    return b
  }
  return signatureStandIns(tx, safe, signers, fill)
}

/** execTransaction's calldata for `tx` with l1StandIns: what to price an L2's L1 data fee on (Arbitrum's
 * NodeInterface.gasEstimateL1Component, the OP Stack's GasPriceOracle.getL1Fee). */
export function l1Calldata(tx: SafeTx, safe: Address, signers: { owner: Address; kind: SignerKind }[]): Hex {
  return execCalldata(tx, l1StandIns(tx, safe, signers))
}

export function signerGas(kind: SignerKind): bigint {
  // Local SafeL2 1.4.1 and 1.5.0 payments with the v1 proxy and leanSPHINCS-f.
  // Counts the signer before the margin, separately from calldata and Safe costs.
  // 180,000 before the signed-deadline owner (main 14f248ec), whose payments cost 22,202 (1.4.1)
  // and 23,429 (1.5.0) gas less: 394,040 and 398,940 in the relayer's flat-owner test (2026-12-17).
  if (kind === 'eoa') return GAS.eoa
  // A leanSPHINCS:160-v1 vote, counted by this table from second and later payments of a one-owner
  // SafeL2 whose member has the type built in (local chain, 2026-12-29): 139,418 to 139,429 (1.4.1)
  // and 136,257 to 136,324 (1.5.0), where a leanSPHINCS-f vote gave 147,200 and 144,090. 150,000
  // keeps the room over the measurement that 158,000 has. Its longer calldata is counted apart.
  return kind === 'flat160' ? 150_000n : 158_000n
}

/**
 * baseGas for `tx` with these signers: intrinsic gas and the calldata of execTransaction with
 * stand-ins of the signatures, and the execution from the gas table with the margin; at least
 * EIP-7623's floor less the inner call. `tx` carries the other refund fields already.
 */
export function baseGasFor(
  tx: SafeTx,
  safe: Address,
  signers: { owner: Address; kind: SignerKind }[],
  opts: { l2: boolean; firstNonce: boolean; receiverSends: boolean; inner: bigint; receiverEmpty?: boolean },
): bigint {
  const cd = execCalldata(tx, standIns(tx, safe, signers))
  const { standard, tokens } = calldataGas(cd)
  let exec = GAS.safe + signers.reduce((a, s) => a + signerGas(s.kind), 0n)
  if (opts.firstNonce) exec += GAS.firstNonce
  if (!opts.receiverSends) exec += GAS.coldReceiver
  const token = BigInt(tx.gasToken) !== 0n
  if (token) exec += GAS.tokenRefund
  if (opts.receiverEmpty) exec += token ? GAS.newReceiverToken : GAS.newReceiverEth
  if (opts.l2) exec += GAS.l2 + (GAS.l2PerTwoBytes * BigInt(size(cd))) / 2n
  exec += (exec * MARGIN_PERCENT) / 100n
  const charged = 21_000n + standard + exec
  const floor = 21_000n + 10n * tokens - opts.inner
  return charged > floor ? charged : floor
}

/** The ETH a transaction sends out of the Safe: its value, or a batch's calls' values. */
export function ethOut(tx: SafeTx): bigint {
  return batchCalls(tx)?.reduce((a, c) => a + c.value, 0n) ?? tx.value
}
