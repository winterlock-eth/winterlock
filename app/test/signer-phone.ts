// A stand-in for the signer phone: it reads a request's bytes back into fields by the document
// alone (docs/signer-protocol.md) and answers one with throwaway keys. It checks nothing.
import { type Hex, bytesToHex, concatHex, getAddress, hexToBytes, hexToString, keccak256, stringToHex, toHex } from 'viem'
import type * as Wasm from '../src/wasm/core.js'
import { EVM } from '../src/lib/derivation'
import type { SafeTx } from '../src/lib/safe'
import type { Core } from '../src/lib/keylog'
import { type Profile, type SignerAsk, type SignerRequest, signerStatements } from '../src/lib/signer-request'

const PROFILES: Record<number, Profile> = { 1: 'leanSphincsF', 2: 'leanSphincsOriginal', 3: 'd6', 4: 'leanSphincs160' }

/** A request's fields, without a check. `key` isn't in a vote's request, `accounts` neither. */
export function readRequest(request: Hex, key: Hex): SignerAsk {
  const bytes = hexToBytes(request)
  let at = 4
  const take = (n: number) => {
    if (at + n > bytes.length) throw new Error('cut short')
    return bytesToHex(bytes.slice(at, (at += n)))
  }
  const big = (n: number) => BigInt(take(n))
  const num = (n: number) => Number(big(n))
  const profile = () => PROFILES[num(1)] as 'leanSphincsF'
  const head = () => ({ digest: take(32), epoch: big(8), writes: big(8) })
  const end = <T>(ask: T) => {
    if (at !== bytes.length) throw new Error('trailing')
    return ask as SignerAsk
  }
  const kind = num(1)
  const top = { chain: num(8), genesis: take(32), plan: take(32) }
  if (kind >= 0x10) {
    const row = big(16)
    const vote = { ...top, row, stamp: take(32), safe: getAddress(take(20)), site: hexToString(take(num(2))), key }
    const content = take(num(4))
    if (kind === 0x11) return end({ ...vote, content: { method: 'personal_sign', params: [content, vote.safe] } })
    if (kind === 0x12) return end({ ...vote, content: { method: 'eth_signTypedData_v4', params: [vote.safe, hexToString(content)] } })
    return end({ ...vote, content: readTx(content) })
  }
  const m = { ...top, stamp: take(32), signer: { profile: profile(), material: take(32) } }
  const rest = (() => {
    switch (kind) {
      case 1: {
        const start = { kind: 'grant', holder: (['phone', 'computer', 'guardian', 'device', 'words'] as const)[num(1)], profile: profile(), row: big(16), head: head() }
        if (!start.holder) throw new Error('unknown holder')
        // one byte of flags: 1 retires first, 2 allows the key's type first, 4, by itself, registers
        // the words' own payment key too, on the head that then follows
        const flags = num(1)
        if (flags > 4) throw new Error('unknown flag')
        const grant = { ...start, retire: (flags & 1) === 1, allow: (flags & 2) === 2, material: take(32), scope: getAddress(take(20)), rights: num(1) }
        return flags === 4 ? { ...grant, words: head() } : grant
      }
      case 2: return { kind: 'configure', profile: profile(), enable: num(1) === 1 }
      case 3: return { kind: 'rotate', head: head(), profile: profile(), words: head(), safe: getAddress(take(20)) }
      case 4: return { kind: 'retire', group: big(8), epoch: big(8) }
      case 5: return { kind: 'possess', head: head(), profile: profile(), material: take(32) }
      case 6:
      case 7: return { kind: kind === 6 ? 'release' : 'accept', head: head(), era: big(8), profile: profile(), material: take(32) }
      case 9: return { kind: 'enrol', profile: profile(), row: big(16), head: head(), scope: getAddress(take(20)), rights: num(1) }
      case 10: return { kind: 'remove', head: head(), keys: Array.from({ length: num(1) }, () => ({ row: big(16), material: take(32) })) }
      default: throw new Error('unknown kind')
    }
  })()
  return end({ ...m, ...rest, deadline: big(8) })
}

function readTx(packed: Hex): SafeTx {
  const b = hexToBytes(packed)
  const part = (from: number, n: number) => bytesToHex(b.slice(from, from + n))
  return {
    to: getAddress(part(0, 20)), value: BigInt(part(20, 32)), operation: b[52] as 0, safeTxGas: BigInt(part(53, 32)),
    baseGas: BigInt(part(85, 32)), gasPrice: BigInt(part(117, 32)), gasToken: getAddress(part(149, 20)),
    refundReceiver: getAddress(part(169, 20)), nonce: BigInt(part(189, 32)), data: bytesToHex(b.slice(221)),
  }
}

/** A throwaway key of the type a signature needs. The core signs only a digest it is told is on
 * record, so the digest itself stands for the record. */
export interface TestKey { public: Hex; sign(op: string, args: any, digest: Uint8Array): Uint8Array }

export function testKey(wasm: typeof Wasm, profile: 'leanSphincsF' | 'leanSphincsOriginal', fill: number): TestKey {
  if (profile === 'leanSphincsOriginal') {
    const seed = new Uint8Array(32).fill(fill)
    const pk = wasm.flat_original_key(seed)
    return { public: toHex(pk), sign: (_, a, digest) => wasm.flat_original_operation(seed, pk, a.ctx, a.op, a.body, digest) }
  }
  const seed = new Uint8Array(16).fill(fill)
  const k = wasm.FlatManagerKey.from_seed_versioned(seed, EVM)
  return {
    public: toHex(k.public_key()),
    sign: (op, a, digest) => {
      if (op === 'flatOperationDigest') return k.flat_sign_operation(a.ctx, a.op, a.body, digest)
      throw new Error('a manager signs no votes')
    },
  }
}

/** A payment key: the only kind that signs votes. Its proof is the end of the Safe's envelope. */
export function paymentKey(wasm: typeof Wasm, fill: number): TestKey {
  const b = wasm.KeyBuilder.device_versioned(new Uint8Array(32).fill(fill), EVM)
  while (b.done() < b.total()) b.step(64)
  const k = b.finish()
  return {
    public: toHex(k.public_key()),
    sign: (op, a, digest) => op === 'flatVoteDigest'
      ? k.flat_sign_vote(a.ctx, a.safe, a.message, a.payload, digest).slice(-4_660)
      : k.flat_sign_operation(a.ctx, a.op, a.body, digest),
  }
}

/** A leanSPHINCS:160-v1 payment key. `public` is its material: the hash of its 40-byte public key. */
export const paymentKey160 = (wasm: typeof Wasm, fill: number) => key160(wasm, new Uint8Array(32).fill(fill))

/** The leanSPHINCS:160-v1 key of 32 random bytes. For the bytes of 24 recovery words it is their own
 * payment key (ERC-8499's default key), as any wallet with those words has it. */
export function key160(wasm: typeof Wasm, entropy: Uint8Array): TestKey {
  const k = wasm.flat_l160_key(entropy)
  const [publicKey, nodes, material] = [k.public_key(), k.kept_nodes(), toHex(k.material())]
  k.free()
  return {
    public: material,
    sign: (op, a, digest) => op === 'flatVoteDigest'
      ? wasm.flat_l160_vote(entropy, publicKey, nodes, a.ctx, a.safe, a.message, a.payload, digest).slice(-6_812)
      : wasm.flat_l160_operation(entropy, publicKey, nodes, a.ctx, a.op, a.body, digest),
  }
}

/** The phone's reply: `keys` sign its statements in order, `material` is the key it names, and
 * `words` the recovery words' own payment key, whose two proofs it names it for. */
export async function phoneReply(core: Core, request: SignerRequest, keys: TestKey[], material?: Hex, made?: Hex, words?: Hex): Promise<Uint8Array> {
  const asked: [string, any][] = []
  const statements = await signerStatements({ call: (op, args) => { asked.push([op, args]); return core.call(op, args) } }, request, made, words)
  const proofs = asked.map(([op, args], i) => toHex(keys[i].sign(op, args, hexToBytes(statements[i].digest))))
  // the words' key by itself comes first; with another key, or with new words, last
  if (words) proofs.splice(material ? -2 : 0, 0, words)
  return hexToBytes(concatHex([stringToHex('WLA1'), toHex(request.kind, { size: 1 }), keccak256(request.bytes), ...(material ? [material] : []), ...proofs]))
}
