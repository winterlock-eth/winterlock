// Requests to the offline signer phone and its replies (docs/signer-protocol.md). A request holds
// the full contents of what the phone signs, never a digest. What the phone refuses is refused here
// first, before a code shows. A reply counts only if it names this exact request and every proof
// holds against the digest computed here.
import {
  type Address, type Hex, bytesToHex, concatHex, encodeAbiParameters, getAddress, getTypesForEIP712Domain,
  hashMessage, hashTypedData, hexToBytes, isAddress, isAddressEqual, isHex, keccak256, parseAbiParameters,
  size, stringToHex, toHex, zeroAddress, zeroHash,
} from 'viem'
import { maxBytes } from '../../../android/rust/fixtures/signer_requests.json'
import manifest from '../../../contracts/flat-owner.json'
import { checkTypedAccounts, personalBytes } from './dapp-message'
import type { TypedData } from './erc7730'
import { flatMember, flatWallet } from './flat-address'
import { type EMPTY_HEAD, type Key as RowKey, NO_KEY, grantStamps, headAfter } from './flat-bootstrap'
import { FLAT_DEADLINE_WINDOW } from './flat-deadline'
import { checkedIntent } from './flat-intent'
import { LEAN160_ID, LEAN160_PROOF_BYTES, LEAN160_PUBLIC_KEY_BYTES } from './flat-lean160'
import { isFlatTestnet } from './flat-networks'
import { DEVICE, TEAM_RIGHTS, WORDS_ROW, context, deviceRow, paysOwnSafe } from './flat-owner'
import { flatSiteMessage } from './flat-site-message'
import type { Core } from './keylog'
import { type SafeTx, encodeForCore } from './safe'
import { PROXY_CREATION_CODE } from './solo'
import { SELF_WHY, selfCallRefusal } from './takeover'

/** The guardian's row. */
export const GUARDIAN_ROW = 2n << 64n
/** How much later than the window a deadline may be by the phone's clock. */
const CLOCK_ALLOWANCE = 600n
const MAX_SITE = 200
const MAX_TYPED = 8_000
/** Bytes of every path, type and value the phone shows, for the domain and the message each. */
const MAX_SHOWN = 16_000
/** The keys one request can remove. */
export const MAX_REMOVED = 4
/** Arrays and structs around a value, not counting the message itself. */
const MAX_DEPTH = 32

export type Profile = 'leanSphincsF' | 'leanSphincsOriginal' | 'd6' | 'leanSphincs160'
/** The key types of a manager, a guardian and a successor. */
type Reusable = 'leanSphincsF' | 'leanSphincsOriginal'
/** The key types of a payment key: leanSPHINCS:160-v1 is for payment keys only. */
export type PaymentType = 'leanSphincsF' | 'leanSphincs160'
/** Every type whose key signs a proof in a reply. */
type Signing = Reusable | PaymentType
type Head = typeof EMPTY_HEAD
interface Key<P = Reusable> { profile: P; material: Hex }

const PROFILES = { leanSphincsF: 1, leanSphincsOriginal: 2, d6: 3, leanSphincs160: 4 } as const
const profileId = (p: Profile) => p === 'leanSphincs160' ? LEAN160_ID : manifest.profiles[p].id as Hex
// A proof's size follows from its key's type. The core's check of the first two picks the type by
// that size. A leanSPHINCS:160-v1 proof is the 40-byte public key and the signature.
const PROOF_BYTES: Record<Signing, number> = { leanSphincsF: 4_660, leanSphincsOriginal: 5_684, leanSphincs160: LEAN160_PROOF_BYTES }
const PAYMENT_TYPES: readonly Profile[] = ['leanSphincsF', 'leanSphincs160']

export interface GrantAsk extends Key<Signing> {
  kind: 'grant'
  /** Who holds the key. The phone makes its own, so its `material` is zero here. A `device` is
   * another one that signs, without the wallet's words: it made its key for an EnrolAsk before.
   * `words`: the recovery words' own payment key, by itself, whose material the phone answers with. */
  holder: 'phone' | 'computer' | 'guardian' | 'device' | 'words'
  row: bigint
  head: Head
  /** retire the row's group first; `head` is then the group's head before that */
  retire: boolean
  /** Allow the key's type first: the signer also signs what a `configure` that enables it signs,
   * under this request's deadline, and that proof comes last in the reply. For a member that
   * doesn't allow the type yet: a new one, or one after a recovery. */
  allow?: boolean
  /** Register the recovery words' own payment key too (WORDS_ROW), on this head of its group: with a
   * key for the wallet's own Safe, and with neither `retire` nor `allow`. */
  words?: Head
  scope: Address
  rights: number
}

/** For a device without the wallet's words: it makes a payment key for this place and proves that it
 * holds it. Whoever has the words then grants that key, in a GrantAsk with holder `device`, the
 * device's `material` and the same place and deadline. The chain needs both proofs. `head` is the
 * one that the grant writes on: after a retirement, the empty head of the next epoch. */
export interface EnrolAsk {
  kind: 'enrol'
  profile: PaymentType
  row: bigint
  head: Head
  scope: Address
  rights: number
}

/** End keys of one device: `keys` are rows of its block in rising order, so its key for the wallet's
 * own Safe goes first, each with the material the chain has there. The reply has a proof for each,
 * in order, and each holds only once the one before it is on chain. */
export interface RemoveAsk {
  kind: 'remove'
  head: Head
  keys: { row: bigint; material: Hex }[]
}

export type ManagementAsk = { chain: number; genesis: Hex; plan: Hex; stamp: Hex; signer: Key; deadline: bigint } & (
  | GrantAsk
  | EnrolAsk
  | RemoveAsk
  | { kind: 'configure'; profile: Profile; enable: boolean }
  /** New words. Their own payment key replaces the old words' one, on the head `words` of its group, in
   * the same transaction and after the manager's: the old words would pay on otherwise. */
  | { kind: 'rotate'; head: Head; profile: Reusable; words: Head; safe: Address }
  | { kind: 'retire'; group: bigint; epoch: bigint }
  | ({ kind: 'possess'; head: Head } & Key)
  | ({ kind: 'release' | 'accept'; head: Head; era: bigint } & Key)
)

export interface VoteAsk {
  chain: number
  genesis: Hex
  plan: Hex
  row: bigint
  stamp: Hex
  safe: Address
  /** the payment key the grant registered, as its material; it isn't in the request */
  key: Hex
  /** that key's type, which isn't in the request either; leanSPHINCS-f if not given */
  profile?: PaymentType
  /** the site that asked, if one did */
  site?: string
  /** other accounts of this wallet, which no typed data may name as its contract */
  accounts?: Address[]
  /** a transaction, or a site's message as it asked for it */
  content: SafeTx | { method: 'personal_sign' | 'eth_signTypedData_v4'; params: unknown[] }
}

export type SignerAsk = ManagementAsk | VoteAsk

/** An encoded request. Only signerRequest makes one. */
export interface SignerRequest {
  readonly kind: number
  readonly bytes: Hex
  readonly hash: Hex
}

/** A statement in the contract's numbering (6 is a vote), with the digest to sign. */
export interface Statement { op: number; digest: Hex }
export interface SignerReply {
  /** a granted key, or the next manager's */
  material?: Hex
  /** the recovery words' own payment key, where the request registers it */
  words?: Hex
  /** in the order of the reply */
  proofs: (Statement & { proof: Hex })[]
}

/** The keys a reply names: the one the phone made, and the recovery words' own payment key. */
interface Named { made?: Hex; words?: Hex }
interface Expected {
  op: number
  /** the key that signs, or which of the keys the reply names */
  by: { profile: Signing; material: Hex | keyof Named }
  /** the reply names the words' key just before this proof */
  names?: true
  digest(core: Core, keys: Named): Promise<Uint8Array>
}
interface Plan {
  expected: Expected[]
  /** the reply starts with a key: this one, or a new one that isn't any of `not` */
  material?: { is: Hex } | { not: Hex[] }
  /** the manager's keys, none of which is the words' payment key */
  managers?: Hex[]
}
const plans = new WeakMap<SignerRequest, Plan>()

// --- encoding ---

const refuse = (why: string): never => { throw new Error(why) }

function uint(n: bigint | number, bytes: number): Hex {
  const v = BigInt(n)
  if (v < 0n || v >= 1n << BigInt(8 * bytes)) refuse('A number in the phone’s request is out of range.')
  return toHex(v, { size: bytes })
}

function word(h: Hex): Hex {
  if (!/^0x[\da-fA-F]{64}$/.test(h) || h === zeroHash) refuse('A key or registration in the phone’s request is missing.')
  return h.toLowerCase() as Hex
}

function headHex(h: Head): Hex {
  if (!/^0x[\da-fA-F]{64}$/.test(h.digest) || (h.digest === zeroHash) !== (h.writes === 0n)) refuse('The signer’s history in the phone’s request is inconsistent.')
  return concatHex([h.digest, uint(h.epoch, 8), uint(h.writes, 8)])
}

const wellFormed = (s: string) => new TextDecoder().decode(new TextEncoder().encode(s)) === s

/** The type of a manager, a guardian or a successor. */
function reusable(p: Profile): Hex {
  if (p === 'leanSphincs160') refuse('This key type is only for payment keys.')
  if (p !== 'leanSphincsF' && p !== 'leanSphincsOriginal') refuse('A one-time key can’t hold this role.')
  return uint(PROFILES[p], 1)
}

/** Whether the phone signs for a chain: the test networks, and local Anvil in a build for it. */
const supported = (chain: number) =>
  isFlatTestnet(chain) || (import.meta.env.DEV && !!import.meta.env.VITE_FLAT_RPC && (chain === 31337 || chain === 31338))

interface Place { chain: number; owner: Address; own?: Address }

/** The rows of payment keys, each with the Safe it may pay from. */
function checkScope({ owner, own }: Place, row: bigint, safe: Address) {
  if (!isAddress(safe, { strict: false }) || isAddressEqual(safe, zeroAddress) || isAddressEqual(safe, owner)) refuse('Invalid Safe address.')
  const at = deviceRow(row)?.at
  if (at === 0) {
    if (own && !isAddressEqual(safe, own)) refuse('That address isn’t this wallet’s own Safe.')
  } else if (at === undefined || at === 1) refuse('That place in the signer isn’t for a payment key.')
  else if (own && isAddressEqual(safe, own)) refuse('This wallet’s own Safe has a different payment key.')
}

/** The own Safe, where a request names it apart from a payment key's row. */
function checkOwn({ owner, own }: Place, safe: Address) {
  if (!isAddress(safe, { strict: false }) || isAddressEqual(safe, zeroAddress) || isAddressEqual(safe, owner)) refuse('Invalid Safe address.')
  if (own && !isAddressEqual(safe, own)) refuse('That address isn’t this wallet’s own Safe.')
}

/** Encode what the phone is to sign, or say why it wouldn't. `now` is in Unix seconds. */
export function signerRequest(ask: SignerAsk, now = BigInt(Math.floor(Date.now() / 1000))): SignerRequest {
  const { chain } = ask
  if (!supported(chain)) refuse('The phone doesn’t sign for this network.')
  const genesis = word(ask.genesis)
  const { owner } = flatMember(genesis)
  // a local chain's Safe has its own proxy code, so the phone takes its address from the request
  const place: Place = { chain, owner, own: isFlatTestnet(chain) ? flatWallet(genesis, PROXY_CREATION_CODE).safe : undefined }
  const { kind, body, plan } = 'kind' in ask ? management(ask, place, genesis, now) : vote(ask, place)
  const bytes = concatHex([stringToHex('WLQ1'), uint(kind, 1), uint(chain, 8), genesis, body]).toLowerCase() as Hex
  if (size(bytes) > maxBytes) refuse('This request is too large for the phone.')
  const request = Object.freeze({ kind, bytes, hash: keccak256(bytes) })
  plans.set(request, plan)
  return request
}

interface Encoded { kind: number; body: Hex; plan: Plan }

// --- management ---

const KINDS = { grant: 1, configure: 2, rotate: 3, retire: 4, possess: 5, release: 6, accept: 7, enrol: 9, remove: 10 } as const
const HOLDERS = { phone: 0, computer: 1, guardian: 2, device: 3, words: 4 } as const

/** The place, type and rights of a payment key. */
function checkPayment(k: Pick<GrantAsk, 'profile' | 'row' | 'scope' | 'rights'>, place: Place) {
  checkScope(place, k.row, k.scope)
  if (!PAYMENT_TYPES.includes(k.profile)) refuse('A payment key can’t have this key type.')
  if (k.rights !== (paysOwnSafe(k.row) ? 24 : 8)) refuse('These rights don’t fit a payment key.')
}

function checkGrant(g: GrantAsk, signer: { profile: Profile; material: Hex }, place: Place) {
  if ((g.holder === 'phone' || g.holder === 'words') !== (g.material === zeroHash) || g.material.toLowerCase() === signer.material) refuse('The key in this request doesn’t match who should hold it.')
  if (g.holder === 'guardian') {
    if (g.row !== GUARDIAN_ROW || g.rights !== 32 || g.scope !== zeroAddress || g.retire || g.allow || g.words) refuse('A guardian can only get the right to recover.')
    reusable(g.profile)
    return
  }
  if (g.holder === 'words') {
    if (g.row !== WORDS_ROW || g.profile !== 'leanSphincs160' || g.rights !== TEAM_RIGHTS || g.retire || g.words) refuse('The recovery words’ payment key can only pay from this wallet’s own Safe.')
    return checkOwn(place, g.scope)
  }
  checkPayment(g, place)
  if (g.words && (!paysOwnSafe(g.row) || g.retire || g.allow)) refuse('The recovery words’ payment key comes only with a key for this wallet’s own Safe, and nothing else.')
  if (g.allow && g.profile === signer.profile) refuse('The wallet’s own key type is always allowed.')
  // it would end the keys of every device, so never where one is added beside them
  if (g.retire && g.row !== DEVICE) refuse('Only a new key for this wallet’s own Safe can replace the old ones.')
}

function management(ask: ManagementAsk, place: Place, genesis: Hex, now: bigint): Encoded {
  const plan = word(ask.plan)
  const stamp = word(ask.stamp)
  const signer = { profile: ask.signer.profile, material: word(ask.signer.material) }
  const { deadline } = ask
  if (deadline <= now) refuse('This request has expired. Start again, or check this computer’s clock.')
  if (deadline > now + FLAT_DEADLINE_WINDOW + CLOCK_ALLOWANCE) refuse('The deadline is too far ahead. Check this computer’s clock.')
  const statement = (op: number, by: Expected['by'], body: (keys: Named) => Hex, row = 0n, at: (keys: Named) => Hex = () => stamp): Expected => ({
    op, by,
    digest: (core, keys) => core.call('flatOperationDigest', { ctx: context(place.chain, place.owner, plan, row, at(keys)), op, body: hexToBytes(body(keys)) }),
  })
  const write = (row: bigint, head: Head, k: RowKey) =>
    encodeAbiParameters(parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
      [row, head.digest, head.epoch, head.writes, k.profile, k.material, k.scope, k.start, k.height, k.rights, deadline])
  const reusableKey = (profile: Signing, material: Hex, scope: Address, rights: number): RowKey =>
    ({ profile: profileId(profile), material, scope, start: 0n, height: 0, rights })
  const edit = (row: bigint, head: Head, ...key: Parameters<typeof reusableKey>) => write(row, head, reusableKey(...key))
  /** The words' own payment key, on `head` of its group: the grant by the manager `by`, whose
   * registration is `at`, and the key's possession. */
  const wordsKey = (head: Head, safe: Address, by: Expected['by'] = signer, at?: (keys: Named) => Hex): Expected[] => {
    const body = ({ words }: Named) => edit(WORDS_ROW, head, 'leanSphincs160', words!, safe, TEAM_RIGHTS)
    return [{ ...statement(1, by, body, 0n, at), names: true }, statement(2, { profile: 'leanSphincs160', material: 'words' }, body, 0n, at)]
  }
  const retirement = (group: bigint, epoch: bigint) =>
    encodeAbiParameters(parseAbiParameters('uint64,uint64,uint64'), [group, epoch, deadline])
  const configuration = (profile: Profile, enable: boolean) =>
    encodeAbiParameters(parseAbiParameters('bytes32,bool,uint64'), [profileId(profile), enable, deadline])
  const fields = (): { parts: Hex[]; expected: Expected[]; material?: Plan['material'] } => {
    switch (ask.kind) {
      case 'grant': {
        checkGrant(ask, signer, place)
        const { head, row, retire, allow, words, profile, scope, rights } = ask
        // one byte of flags: 1 retires first, 2 allows the key's type first, 4 registers the words' key too
        const flags = (retire ? 1 : 0) + (allow ? 2 : 0) + (words ? 4 : 0)
        const parts = [uint(HOLDERS[ask.holder], 1), uint(PROFILES[profile], 1), uint(row, 16), headHex(head), uint(flags, 1), ask.material, scope, uint(rights, 1),
          ...(words ? [headHex(words)] : [])]
        const allowance = allow ? [statement(0, signer, () => configuration(profile, true))] : []
        if (ask.holder === 'words') return { parts, expected: [...wordsKey(head, scope), ...allowance] }
        const phone = ask.holder === 'phone'
        const on = retire ? { digest: zeroHash, epoch: head.epoch + 1n, writes: 0n } : head
        uint(on.epoch, 8)
        const body = ({ made }: Named) => edit(row, on, profile, phone ? made! : ask.material, scope, rights)
        return {
          parts, material: phone ? { not: [signer.material, genesis] } : { is: word(ask.material) },
          expected: [
            statement(1, signer, body),
            ...(phone ? [statement(2, { profile, material: 'made' }, body)] : []),
            ...(retire ? [statement(3, signer, () => retirement(row >> 64n, head.epoch))] : []),
            ...allowance,
            ...(words ? wordsKey(words, scope) : []),
          ],
        }
      }
      case 'enrol': {
        checkPayment(ask, place)
        const { profile, row, head, scope, rights } = ask
        return {
          parts: [uint(PROFILES[profile], 1), uint(row, 16), headHex(head), scope, uint(rights, 1)],
          material: { not: [signer.material, genesis] },
          expected: [statement(2, { profile, material: 'made' }, ({ made }) => edit(row, head, profile, made!, scope, rights))],
        }
      }
      case 'remove': {
        const { keys } = ask
        if (!keys.length || keys.length > MAX_REMOVED) refuse(`One request removes 1 to ${MAX_REMOVED} keys.`)
        // each key was written once, so a head with fewer writes can't be the chain's
        if (ask.head.writes < BigInt(keys.length)) refuse('The signer’s history in the phone’s request is inconsistent.')
        let head = ask.head
        const expected = keys.map(({ row, material }, i) => {
          const place = deviceRow(row) ?? refuse('Only payment keys can be removed.')
          if (i && (row <= keys[i - 1].row || place.block !== deviceRow(keys[i - 1].row)!.block)) refuse('One request removes the keys of one device, in the order of their places.')
          if (word(material) === signer.material) refuse('The key in this request isn’t a payment key.')
          const on = head
          head = headAfter(row, on, NO_KEY)
          return statement(1, signer, () => write(row, on, NO_KEY))
        })
        return { parts: [headHex(ask.head), uint(keys.length, 1), ...keys.flatMap(k => [uint(k.row, 16), k.material])], expected }
      }
      case 'configure': {
        const { profile, enable } = ask
        if (!enable && profile === signer.profile) refuse('Turning off the manager’s own key type would lock the wallet.')
        return {
          parts: [uint(PROFILES[profile], 1), uint(enable ? 1 : 0, 1)],
          expected: [statement(0, signer, () => configuration(profile, enable))],
        }
      }
      case 'rotate': {
        const { head, profile, words, safe } = ask
        checkOwn(place, safe)
        const next = { profile, material: 'made' } as const
        const key = ({ made }: Named) => reusableKey(profile, made!, zeroAddress, 3)
        const body = (keys: Named) => write(0n, head, key(keys))
        // The next manager grants its words' key, under the registration this change gives it.
        const at = (keys: Named) => grantStamps(place.chain, place.owner, plan, stamp, profileId(signer.profile))(0n, head, key(keys))
        return {
          parts: [headHex(head), reusable(profile), headHex(words), safe], material: { not: [signer.material, genesis] },
          expected: [statement(1, signer, body), statement(2, next, body), ...wordsKey(words, safe, next, at)],
        }
      }
      case 'retire':
        if (ask.group !== 1n && ask.group !== 2n) refuse('Only payment keys or a guardian can be retired.')
        return { parts: [uint(ask.group, 8), uint(ask.epoch, 8)], expected: [statement(3, signer, () => retirement(ask.group, ask.epoch))] }
      case 'possess': {
        const { head, profile } = ask
        const material = word(ask.material)
        if (material === signer.material) refuse('The guardian needs a key of its own.')
        // the header names the manager, whose plan this joins; the guardian's key signs
        return {
          parts: [headHex(head), reusable(profile), material],
          expected: [statement(2, { profile, material }, () => edit(GUARDIAN_ROW, head, profile, material, zeroAddress, 32))],
        }
      }
      case 'release':
      case 'accept': {
        const { head, era, profile } = ask
        const material = word(ask.material)
        if (era < 2n) refuse('Invalid reset era.')
        if (ask.kind === 'release' && material === signer.material) refuse('The successor needs a key of its own.')
        if (ask.kind === 'accept' && (material !== signer.material || profile !== signer.profile)) refuse('Only the successor can accept.')
        const body = () => encodeAbiParameters(parseAbiParameters('bytes32,uint64,uint64,uint64,uint128,bytes32,bytes32,uint64'),
          [head.digest, head.epoch, head.writes, era, 0n, profileId(profile), material, deadline])
        return {
          parts: [headHex(head), uint(era, 8), reusable(profile), material],
          expected: [statement(ask.kind === 'release' ? 4 : 5, signer, body, GUARDIAN_ROW)],
        }
      }
    }
  }
  const { parts, expected, material } = fields()
  return {
    kind: KINDS[ask.kind], plan: { expected, material, managers: [signer.material, genesis] },
    body: concatHex([plan, stamp, reusable(signer.profile), signer.material, ...parts, uint(deadline, 8)]),
  }
}

// --- votes ---

function paymentType(p: PaymentType = 'leanSphincsF'): PaymentType {
  if (!PAYMENT_TYPES.includes(p)) refuse('A payment key can’t have this key type.')
  return p
}

function vote(ask: VoteAsk, place: Place): Encoded {
  const { chain, owner } = place
  const { row, content, site = '' } = ask
  const plan = word(ask.plan)
  const stamp = word(ask.stamp)
  checkScope(place, row, ask.safe)
  const safe = getAddress(ask.safe)
  const name = stringToHex(site)
  if (size(name) > MAX_SITE || !wellFormed(site)) refuse('This site’s name is too long for the phone.')
  const { kind, bytes, payload } = 'method' in content ? message(ask, content, owner, safe) : transaction(chain, owner, safe, content)
  return {
    kind,
    body: concatHex([plan, uint(row, 16), stamp, safe, uint(size(name), 2), name, uint(size(bytes), 4), bytes]),
    plan: { expected: [{
      op: 6, by: { profile: paymentType(ask.profile), material: word(ask.key) },
      digest: core => core.call('flatVoteDigest', { ctx: context(chain, owner, plan, row, stamp), safe: hexToBytes(safe), message: kind !== 0x10, payload: hexToBytes(payload) }),
    }] },
  }
}

function transaction(chain: number, owner: Address, safe: Address, raw: SafeTx) {
  const tx = { ...raw, to: getAddress(raw.to), gasToken: getAddress(raw.gasToken), refundReceiver: getAddress(raw.refundReceiver) }
  if (tx.operation !== 0) refuse('The phone signs only plain calls, not a delegatecall or a batch.')
  const self = selfCallRefusal(tx, safe, false)
  if (self) refuse(`The phone doesn’t sign this. It calls the Safe itself (${self}). ${SELF_WHY}`)
  // what is left of the calls to the Safe is a cancellation
  if (tx.to !== safe) {
    const { nonce, to, value, data } = tx
    if (value === 0n && data === '0x') refuse('This payment has no amount.')
    checkedIntent(chain, { safe, owner }, data === '0x' ? { kind: 'eth', nonce, to, value } : { kind: 'call', nonce, to, value, data })
    if (data.toLowerCase().startsWith('0xa9059cbb')) checkTokenTransfer(tx, owner, safe)
  }
  uint(tx.nonce, 8)
  if (tx.gasPrice === 0n) {
    if (tx.safeTxGas || tx.baseGas || tx.gasToken !== zeroAddress || tx.refundReceiver !== zeroAddress) refuse('This payment names a fee that isn’t paid. The phone doesn’t sign it.')
  } else {
    if (tx.gasPrice !== 1n || tx.gasToken !== zeroAddress) refuse('The phone signs only a network fee in ETH with a gas price of 1.')
    if (tx.refundReceiver === zeroAddress) refuse('This fee names no receiver, so the Safe would pay whoever submits the transaction. The phone doesn’t sign it.')
    if (tx.refundReceiver === safe || tx.refundReceiver === owner) refuse('This address can’t receive the network fee.')
    for (const gas of [tx.safeTxGas, tx.baseGas, tx.safeTxGas + tx.baseGas]) uint(gas, 8)
  }
  const bytes = bytesToHex(encodeForCore(tx))
  return { kind: 0x10, bytes, payload: bytes }
}

/** The wallet's rules for its listed tokens (flat-intent.ts), for any contract's transfer. */
function checkTokenTransfer(tx: SafeTx, owner: Address, safe: Address) {
  const [, to, amount] = /^0xa9059cbb0{24}([\da-f]{40})([\da-f]{64})$/i.exec(tx.data) ?? refuse('This token transfer is malformed.')
  if (tx.value !== 0n || BigInt(`0x${amount}`) === 0n) refuse('This token transfer has no amount, or has ETH attached.')
  if ([zeroAddress, safe, owner, tx.to].some(a => isAddressEqual(a, `0x${to}`))) refuse('Choose a recipient other than the zero address, this Safe, its owner or the token.')
}

function message({ chain, row, accounts = [] }: VoteAsk, { method, params }: Exclude<VoteAsk['content'], SafeTx>, owner: Address, safe: Address) {
  if (!paysOwnSafe(row)) refuse('A shared Safe’s payment key doesn’t sign messages.')
  // the site's own request, by the checks and the decoder of its review
  const { hash, view } = flatSiteMessage({ safe, owner }, chain, method, params)
  if (method === 'personal_sign') {
    const bytes = bytesToHex(personalBytes(params, safe))
    if (hashMessage({ raw: bytes }) !== hash) refuse('The phone would read a different message.')
    return { kind: 0x11, bytes, payload: hash }
  }
  const data = view!.typed!.data!
  const check = checkTypedAccounts({ wallet: true, accounts: accounts.map(a => [a, 'joined']) }, data)
  if (check?.refused) refuse(check.refused)
  return { kind: 0x12, bytes: stringToHex(phoneTypedData(data, hash)), payload: hash }
}

// --- typed data ---

const UNREADABLE = 'The phone can’t show this typed message, so it doesn’t sign it.'
const TOO_LONG = 'This typed message is too long to review on the phone.'
const DOMAIN: Record<string, string> = { name: 'string', version: 'string', chainId: 'uint256', verifyingContract: 'address', salt: 'bytes32' }
const ATOMIC = /^(string|bytes|address|bool|u?int(?:8|16|24|32|40|48|56|64|72|80|88|96|104|112|120|128|136|144|152|160|168|176|184|192|200|208|216|224|232|240|248|256)|bytes(?:[1-9]|[12]\d|3[0-2]))$/
const IDENTIFIER = /^[A-Za-z_$][\w$]{0,127}$/
const ARRAY = /^(.*)\[([1-9]\d*)?\]$/

function integer(kind: string, v: unknown): number | string {
  if (typeof v === 'number' && !Number.isSafeInteger(v)) refuse('This typed message has a number that isn’t exact.')
  if (typeof v !== 'number' && typeof v !== 'bigint' && !(typeof v === 'string' && /^(-?\d+|0x[\da-f]+)$/i.test(v))) refuse(UNREADABLE)
  const n = BigInt(v as string)
  const [, unsigned, width] = /^(u?)int(\d+)$/.exec(kind)!
  const bits = BigInt(width) - (unsigned ? 0n : 1n)
  if (n >= 1n << bits || n < (unsigned ? 0n : -(1n << bits))) refuse(UNREADABLE)
  return typeof v === 'number' ? Number(n) : String(n)
}

/** A site's typed data in the one form the phone reads: only signed fields, in their types' order,
 * exact integers and the domain's type spelled out. `hash` is the site's original's. */
export function phoneTypedData(data: TypedData, hash: Hex): string {
  const { primaryType } = data
  const types: TypedData['types'] = { ...(!Object.hasOwn(data.types, 'EIP712Domain') && { EIP712Domain: getTypesForEIP712Domain({ domain: data.domain }) }), ...data.types }
  const base = (kind: string): string => {
    const array = ARRAY.exec(kind)
    return array ? base(array[1]) : kind
  }
  for (const [name, fields] of Object.entries(types)) {
    if (!IDENTIFIER.test(name) || ATOMIC.test(name) || !Array.isArray(fields) || new Set(fields.map(f => f?.name)).size !== fields.length) refuse(UNREADABLE)
    for (const f of fields) {
      if (typeof f?.name !== 'string' || typeof f.type !== 'string' || !IDENTIFIER.test(f.name)) refuse(UNREADABLE)
      const b = base(f.type)
      if (!ATOMIC.test(b) && !Object.hasOwn(types, b)) refuse(UNREADABLE)
    }
  }
  if (!Object.hasOwn(types, primaryType)) refuse(UNREADABLE)
  for (const f of types.EIP712Domain) if (!Object.hasOwn(DOMAIN, f.name) || DOMAIN[f.name] !== f.type) refuse(UNREADABLE)
  // a domain value the types leave out isn't signed: it must not look as if it were
  for (const [k, v] of Object.entries(data.domain)) if (v !== undefined && !types.EIP712Domain.some(f => f.name === k)) refuse(`This message names its ${k in DOMAIN ? k : 'domain'} without signing it. The phone doesn’t sign it.`)

  let shown = 0
  /** One line on the phone: a value, or an empty array. */
  const line = (path: string, kind: string, shows: string) => {
    shown += size(stringToHex(path + kind + shows))
    if (shown > MAX_SHOWN) refuse(TOO_LONG)
  }
  const value = (path: string, kind: string, v: unknown, depth: number): unknown => {
    if (depth > MAX_DEPTH) refuse(UNREADABLE)
    const array = ARRAY.exec(kind)
    if (array) {
      if (!Array.isArray(v) || (array[2] && v.length !== Number(array[2]))) return refuse(UNREADABLE)
      if (!v.length) line(path, kind, '[]')
      return v.map((x, i) => value(`${path}[${i}]`, array[1], x, depth + 1))
    }
    if (Object.hasOwn(types, kind)) return struct(path, kind, v, depth + 1)
    const out = atom(kind, v)
    line(path, kind, String(out))
    return out
  }
  const atom = (kind: string, v: unknown): unknown => {
    if (/^u?int/.test(kind)) return integer(kind, v)
    if (kind === 'bool') return typeof v === 'boolean' ? v : refuse(UNREADABLE)
    if (typeof v !== 'string') return refuse(UNREADABLE)
    if (kind === 'string') return wellFormed(v) ? v : refuse(UNREADABLE)
    if (kind === 'address') return isAddress(v, { strict: false }) ? getAddress(v) : refuse(UNREADABLE)
    if (!isHex(v) || v.length % 2 || (kind !== 'bytes' && size(v) !== Number(kind.slice(5)))) return refuse(UNREADABLE)
    return v.toLowerCase()
  }
  const struct = (path: string, name: string, v: unknown, depth: number): Record<string, unknown> => {
    if (!v || typeof v !== 'object' || Array.isArray(v)) return refuse(UNREADABLE)
    return Object.fromEntries(types[name].map(f => [f.name, value(path ? `${path}.${f.name}` : f.name, f.type, Object.hasOwn(v, f.name) ? (v as Record<string, unknown>)[f.name] : undefined, depth)]))
  }

  const domain = struct('', 'EIP712Domain', data.domain, 0)
  shown = 0
  const json = JSON.stringify({
    types: Object.fromEntries(Object.entries(types).map(([name, fields]) => [name, fields.map(({ name, type }) => ({ name, type }))])),
    primaryType, domain, message: struct('', primaryType, data.message, 0),
  })
  const sent = JSON.parse(json)
  if (JSON.stringify(sent.message, null, 2).length > MAX_TYPED) refuse(TOO_LONG)
  if (hashTypedData(sent) !== hash) refuse('The phone would read a different message from the site’s.')
  return json
}

// --- the phone's side ---

/** The manager's public key from the phone's setup code. */
export function readSetupCode(bytes: Uint8Array): Hex {
  if (bytes.length !== 36 || bytesToHex(bytes.subarray(0, 4)) !== stringToHex('WLS1')) refuse('This isn’t the signer app’s setup code.')
  return word(bytesToHex(bytes.subarray(4)))
}

const planOf = (request: SignerRequest): Plan => plans.get(request) ?? refuse('This request wasn’t made here.')

/** What the reply must sign. `made` is the key the phone made for the request, if it makes one, and
 * `words` the recovery words' own payment key, if it registers that. */
export function signerStatements(core: Core, request: SignerRequest, made?: Hex, words?: Hex): Promise<Statement[]> {
  const { expected, material } = planOf(request)
  if ((!!material && 'not' in material) !== !!made) refuse('The phone’s new key is missing.')
  if (expected.some(e => e.names) !== !!words) refuse('The recovery words’ payment key is missing.')
  return Promise.all(expected.map(async e => ({ op: e.op, digest: bytesToHex(await e.digest(core, { made, words })) })))
}

/** A reply cut into its key and proofs, before any proof is checked. */
export function readReply(request: SignerRequest, bytes: Uint8Array): { material?: Hex; words?: Hex; proofs: Uint8Array[] } {
  const { expected, material, managers = [] } = planOf(request)
  if (bytesToHex(bytes.subarray(0, 4)) !== stringToHex('WLA1')) refuse('This isn’t the signer app’s reply.')
  if (bytes[4] !== request.kind || bytesToHex(bytes.subarray(5, 37)) !== request.hash) refuse('This reply answers a different request.')
  let at = 37
  const take = (n: number) => bytes.slice(at, (at += n))
  const key = material && bytesToHex(take(32))
  let words: Hex | undefined
  const proofs = expected.map(e => {
    if (e.names) words = bytesToHex(take(32))
    return take(PROOF_BYTES[e.by.profile])
  })
  if (at !== bytes.length) refuse('This reply isn’t complete.')
  if (material && ('is' in material ? key !== material.is : key === zeroHash || material.not.includes(key!))) refuse('The phone answered with an unexpected key.')
  if (words && [zeroHash, key, ...managers].includes(words)) refuse('The phone answered with an unexpected key.')
  return { ...(key && { material: key }), ...(words && { words }), proofs }
}

/** Whether `proof` is the proof of `digest` by the key that a member's row names with `material`,
 * a key of the type `profile`. A leanSPHINCS:160-v1 proof starts with its public key, whose hash is
 * the key's material. */
export async function proofHolds(core: Core, profile: Profile, material: Hex, digest: Uint8Array, proof: Uint8Array): Promise<boolean> {
  if (profile !== 'leanSphincs160')
    return await core.call<boolean>('flatOriginalVerify', { publicKey: hexToBytes(material), digest, proof }) === true
  const publicKey = proof.subarray(0, LEAN160_PUBLIC_KEY_BYTES)
  return keccak256(publicKey) === material.toLowerCase() && await core.call<boolean>('flatL160Verify', { publicKey, digest, proof }) === true
}

/** The reply's proofs, each checked against the digest computed here. */
export async function checkReply(core: Core, request: SignerRequest, bytes: Uint8Array): Promise<SignerReply> {
  const { expected, material: rule } = planOf(request)
  const { material, words, proofs } = readReply(request, bytes)
  const statements = await signerStatements(core, request, rule && 'not' in rule ? material : undefined, words)
  for (const [i, { by }] of expected.entries()) {
    const key = by.material === 'made' ? material! : by.material === 'words' ? words! : by.material
    if (!await proofHolds(core, by.profile, key, hexToBytes(statements[i].digest), proofs[i]))
      refuse('A signature in this reply doesn’t hold. Nothing was submitted.')
  }
  return { ...(material && { material }), ...(words && { words }), proofs: statements.map((s, i) => ({ ...s, proof: bytesToHex(proofs[i]) })) }
}
