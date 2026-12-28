// A wallet whose keys are on the offline signer phone (docs/signer-protocol.md): the phone holds the
// manager key and a reusable payment key, this browser only public keys and the signed results. The
// wallet's own code (flat-owner.ts) reviews, checks, seals and submits as for a browser's keys; only
// where a key signs does it come here, for a request the phone answers.
import {
  type Address, type Hex, bytesToHex, concatHex, encodeAbiParameters, hexToBytes, keccak256, parseAbiParameters,
  size, toHex, zeroHash,
} from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { EMPTY_HEAD, flatBootstrap } from './flat-bootstrap'
import { FLAT_DEADLINE_WINDOW } from './flat-deadline'
import { LEAN160_ID } from './flat-lean160'
import { DEVICE, type Env } from './flat-owner'
import { type Core, Refused } from './keylog'
import type { SafeTx } from './safe'
import { assertUnlocked } from './sealed'
import { askPhone } from './signer-exchange'
import { type VoteAsk, signerRequest, signerStatements } from './signer-request'

/** Shown while the phone's code is on screen. */
export const PHONE_STEP = 'Waiting for the offline phone’s signature'

/** The wallet's record (flat-owner.ts, Keys) where the phone holds the keys. It never has a seed. */
export interface PhoneKeys {
  holder: 'phone'
  /** Set up, but not confirmed as on chain yet. */
  enrolling?: true
  chain: number
  /** As Keys.since; missing where the wallet's contracts were there before this record. */
  since?: string
  /** the phone's manager, from its setup code */
  manager: Hex
  /** The type of the phone's payment key, which the setup's request names. Missing: leanSPHINCS-f. */
  type?: 'leanSphincs160'
  /** the phone's payment key, from its first verified reply: its material, as its row holds it */
  publicKey?: Hex
  /** the setup's request, sealed before its code shows: the same bytes show again after a reload */
  asked?: { request: Hex; deadline: string }
  /** The verified reply and the registration it makes, sealed before anything is submitted.
   * `allow`: the manager's proof for allowing the key's type, where the request asked for it. */
  granted?: { deadline: string; registration: Hex; grant: Hex; possession: Hex; allow?: Hex }
  tree?: undefined
  pending?: undefined
  teams?: undefined
}

/** In place of the manager's worker: nothing here can sign as the manager. */
export const noManager: Core & { end(): void } = {
  call: async () => { throw new Refused('The manager key is on the phone.') },
  end() {},
}

/** The setup's grant from the phone, or the one sealed already while its deadline holds at `time`,
 * the latest block's. `landed`: the registration on chain, if the grant is there already; the phone
 * then answers with the key it made for it. `allow`: the member doesn't allow the key's type yet,
 * so the same request asks the manager to allow it, and its proof is kept with the grant's. `save`
 * seals the record. */
export async function phoneGrant(env: Env, k: PhoneKeys, owner: Address, safe: Address, time: bigint, landed: Hex | undefined,
  save: (k: PhoneKeys) => Promise<void>, allow = false) {
  const { chain, manager, granted, publicKey } = k
  // A sealed grant serves again while its deadline holds. One with a proof for allowing the type
  // serves a member that allows it by now too: the grant's own proofs don't depend on it.
  if (granted && publicKey && BigInt(granted.deadline) > time && (granted.allow || !allow)) return { ...k, granted, publicKey }
  const profile = manifest.profiles.leanSphincsF.id as Hex
  const lean = k.type === 'leanSphincs160'
  const { plan, stamp, grantStamp } = flatBootstrap(chain, owner, profile, manager)
  const request = (deadline: bigint, allowing: boolean) => signerRequest({
    kind: 'grant', chain, genesis: manager, plan, stamp, signer: { profile: 'leanSphincsF', material: manager },
    holder: 'phone', profile: lean ? 'leanSphincs160' : 'leanSphincsF', material: zeroHash, row: DEVICE, head: EMPTY_HEAD, retire: false,
    allow: allowing, scope: safe, rights: 24, deadline,
  })
  const now = BigInt(Math.floor(Date.now() / 1000))
  let deadline = BigInt(k.asked?.deadline ?? 0)
  const again = deadline > time && deadline > now
  if (!again) deadline = time + FLAT_DEADLINE_WINDOW
  let asked = request(deadline, allow)
  let allowing = allow
  if (!again) await save(k = { ...k, asked: { request: asked.bytes, deadline: String(deadline) } })
  else if (asked.bytes !== k.asked!.request) {
    // Saved while the member didn't allow the key's type, which it does by now: the same code
    // shows again, and the permission in its reply stays unused.
    const before = lean && !allow ? request(deadline, true) : undefined
    if (before?.bytes !== k.asked!.request) throw new Error('The saved phone request doesn’t match this wallet.')
    asked = before
    allowing = true
  }
  // the reply's order: grant, possession, and last the proof for allowing the type where asked
  const { material, proofs: [grant, possession, allowed] } = await askPhone(env, asked)
  const registration = grantStamp(DEVICE, EMPTY_HEAD, {
    profile: lean ? LEAN160_ID : profile, material: material!, scope: safe, start: 0n, height: 0, rights: 24,
  })
  if (landed && landed !== registration) throw new Error('This wallet pays with another key than this phone’s.')
  const next = {
    ...k, asked: undefined, publicKey: material!,
    granted: { deadline: String(deadline), registration, grant: grant.proof, possession: possession.proof, ...(allowing ? { allow: allowed.proof } : {}) },
  }
  await save(next)
  return next
}

/** What a phone signs a vote for: the wallet as reviewed, on its chain. */
interface At { chain: number; owner: Address; safe: Address; registration: Hex }

/** The phone's request for a vote of the wallet's own Safe. It throws, in words for the review, for
 * whatever the phone would refuse. */
export function phoneVoteRequest(k: PhoneKeys, { chain, owner, safe, registration }: At, content: VoteAsk['content'], site?: string) {
  if (!k.publicKey) throw new Error('Confirm the wallet setup first.')
  const { plan } = flatBootstrap(chain, owner, manifest.profiles.leanSphincsF.id as Hex, k.manager)
  return signerRequest({
    chain, genesis: k.manager, plan, row: DEVICE, stamp: registration, safe, key: k.publicKey, content, site,
    ...(k.type === 'leanSphincs160' ? { profile: k.type } : {}),
  })
}

/** The phone's vote as the Safe's inner contract signature, as the core gives one for a browser's
 * key. `intent` is what the core would sign, and a request that says anything else is refused before
 * its code shows. `cancels`: it takes the nonce of a payment that was signed already. */
export async function phoneVote(env: Env, k: PhoneKeys, at: At, content: VoteAsk['content'],
  intent: { ctx: Uint8Array; safe: Uint8Array; message: boolean; payload: Uint8Array }, site?: string, cancels = false): Promise<Uint8Array> {
  const request = phoneVoteRequest(k, at, content, site)
  const [statement] = await signerStatements(env.core, request)
  if (statement.digest !== bytesToHex(await env.core.call<Uint8Array>('flatVoteDigest', intent)))
    throw new Error('The phone would sign something else than this review.')
  const { proofs: [{ proof }] } = await askPhone(env, request, 'method' in content ? undefined
    : { at: `${at.chain}:${at.safe}:${content.nonce}`, cancels })
  assertUnlocked(env.db)
  return voteEnvelope(DEVICE, 'method' in content ? bytesToHex(intent.payload) : content, proof)
}

/** The owner's envelope around a raw proof (core/src/flat_owner.rs, envelope): the voting key's row, the leaf
 * selector, the ten SafeTx words or a message's hash, the proof's length and the proof. */
export function voteEnvelope(row: bigint, content: SafeTx | Hex, proof: Hex): Uint8Array {
  const word = (n: bigint) => toHex(n, { size: 32 })
  const body = typeof content === 'string'
    ? [word(2n), keccak256(content)]
    : [word(0n), encodeAbiParameters(
        parseAbiParameters('address,uint256,bytes32,uint8,uint256,uint256,uint256,address,address,uint256'),
        [content.to, content.value, keccak256(content.data), content.operation, content.safeTxGas, content.baseGas,
          content.gasPrice, content.gasToken, content.refundReceiver, content.nonce])]
  return hexToBytes(concatHex([word(row), ...body, word(BigInt(size(proof))), proof]))
}
