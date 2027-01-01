// A change of the recovery words. Their two keys are replaced in one transaction on each network: the
// manager's (row 0), and the words' own payment key (WORDS_ROW), which the new manager grants, as the
// old words would still pay without that. The wallet's address, its devices and its guardian stay.
//
// Every network counts on its own. Where the wallet has no signer yet, the first words could still
// make it at this address, so the change makes it there, with the new words. One signing covers every
// network: the signed requests are sealed here until their deadline, so that a closed browser goes on
// without any words. After it, both sets are typed again for the networks that are left. A network
// counts as done only once its chain shows both new keys, whatever a relayer answers.
import { type Address, type Hex, bytesToHex, encodeFunctionData, isAddressEqual, parseAbi, zeroAddress, zeroHash } from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { isMemberCode, short } from './chain'
import { get, remove, writeStrict } from './db'
import { SAFE } from './derivation'
import { FLAT_DEPLOYER } from './flat-address'
import { EMPTY_HEAD, type Key, flatBootstrap } from './flat-bootstrap'
import { FLAT_DEADLINE_WINDOW, blockTime } from './flat-deadline'
import { type OtherKeys, otherKeys, readDevices } from './flat-devices'
import { LEAN160_ID } from './flat-lean160'
import { FLAT_TESTNETS, flatNetworkName, flatTestnets } from './flat-networks'
import {
  type Env, FLAT_VAULT_LOCK, type Local, NotShownError, OWNER_ABI, type Root, TEAM_RIGHTS, WORDS_ROW, addresses, connectFlat, context,
  editBody, readMember, savedKeys, sendFlatBatch, stored, whenShown, wordsChanged,
} from './flat-owner'
import { clockTime } from './flat-refusals'
import { RelayError, flatRelayUrl, flatSigners, wordsFlat } from './flat-relay'
import { OwnCallReady } from './own-manage'
import { fromEndpoint, reverted } from './rpc-errors'
import { type Core, Refused, recordStatelessThen } from './keylog'
import { type Sealed, openRecord } from './sealed'
import { askPhone } from './signer-exchange'
import { signerRequest } from './signer-request'
import { typedSeed } from './words-ask'

const F = manifest.profiles.leanSphincsF.id as Hex
/** A key that a member took, by its id (contracts/src/flat/FlatOwner.sol). */
const SIGNER_ADDED = parseAbi(['event SignerAdded(address indexed account, bytes32 indexed id, address indexed authenticator, bytes12 config)'])
export const WORDS_SETTING = 'flat-words.v1'
/** Held while signed requests are sent, so that two windows don't send the same ones. */
const SENDING = 'winterlock-words'

type Head = typeof EMPTY_HEAD

/** A network against the change: no signer there yet, neither of the new keys, only the new manager
 * (someone sent its half alone, or the second one failed), or both. */
export type WordsState = 'absent' | 'old' | 'half' | 'new'

/** One network's wallet, all read at one block. */
interface Place {
  local: Local
  owner: Address
  safe: Address
  block: bigint
  there: boolean
  /** who manages it now; where it isn't there yet, who will from its creation */
  root: Root
  head: Head
  wordsHead: Head
  /** the words' own payment key there */
  payment: Hex
  /** its type still counts there: a manager can end it, and then no words pay */
  pays: boolean
  /** how often its words were changed */
  changes: bigint
}

export interface WordsNetwork {
  chain: number
  /** missing where it couldn't be read: `error` says why */
  state?: WordsState
  error?: string
  /** the relayer's code for `error`, where it refused */
  code?: string
  /** signed requests for it wait here, so it goes on without any words */
  ready?: boolean
  /** Its signed change was handed out for the person's own account (ownWords) and can still be
   * sent: until when, in seconds. */
  handed?: string
  /** Only the wallet's first words can sign for it: its signer isn't there yet, or never changed. */
  first?: boolean
  /** The key of the words that manage it now; missing where its signer isn't there yet. */
  key?: Hex
  /** Who else has a key there, which a change of words leaves as it is. After a change it was read
   * in a block with it, as another key can have come until then; missing if that couldn't be read. */
  others?: OtherKeys
}

export interface WordsRead {
  /** the wallet's first manager, from which its address follows */
  genesis: Hex
  safe: Address
  holder?: 'phone'
  networks: WordsNetwork[]
  places: Place[]
  /** the new keys of a change that isn't finished; `payment` where this browser started it */
  to?: Hex
  payment?: Hex
  /** the key of the newest words this browser knows of */
  newest: Hex
}

/** The signed requests of one network. */
interface Part {
  chain: number
  /** the manager that signed, and the heads both keys are written on */
  from: Hex
  head: Hex
  wordsHead: Hex
  deadline: string
  /** missing where the new manager was there already */
  change?: { grant: Hex; possession: Hex }
  words: { grant: Hex; possession: Hex }
  /** Signed requests of this network were handed out for the person's own account (ownWords):
   * whoever has them can send them until this time (seconds), also after the wallet was closed.
   * This part's own deadline, or that of an earlier part for the same new words. */
  handed?: string
}
interface Journal {
  genesis: Hex
  to: Hex
  payment: Hex
  parts: Part[]
  /** the networks not known to have both new keys */
  left: number[]
}

/** A manager's key as the phone shows it (android/rust, `short`), to tell the wallet's own keys apart. */
export const keyShort = (key: Hex) => `${key.slice(0, 10)}...${key.slice(-8)}`

/** Beside the phone's code where it may not know the words in use, and then shows two keys to compare. */
export const compareKeys = (network: string, its: Hex, newest: Hex) => its === newest
  ? `If your phone asks you to compare keys: ${keyShort(its)} is the newest that your wallet uses. Go on only if you wrote down the phone’s own words after those.`
  : `If your phone asks you to compare keys: ${keyShort(newest)} is your newest words’ key. ${network} still uses ${keyShort(its)}.`

export const WORDS_CHANGE_REFUSED = {
  setup: 'Confirm the wallet setup first.',
  old: 'These words don’t manage your wallet. Type the ones you are replacing, in order.',
  same: 'These are the words you are replacing.',
  other: 'These aren’t the new words that your wallet uses on its other networks.',
  typed: (networks: string) => `These words were already replaced on ${networks}. Make other new words instead.`,
  replaced: (networks: string) => `Your phone used words that were already replaced on ${networks}. Nothing was sent. Set the phone up with your newest words, or let it make new ones.`,
  nothing: 'No network is left to change.',
  // for the person's own account (lib/own-manage.ts)
  ownStale: (network: string) => `What you approved for ${network} no longer counts there. Go on with the change to approve it again.`,
  ownAbsent: (network: string) => `Your wallet isn’t set up on ${network} yet. Only the relayer can send the change there.`,
  /** no other new words while a change handed out for the own account can still be sent */
  handed: (networks: string, at: string) => `You prepared this change on ${networks} for your own account to send. It can still be sent until ${at}, so other new words can’t be made before then.`,
}

/** In a network's row where its endpoint gave no answer. */
export const WORDS_UNREAD = 'This network can’t be read right now.'
/** Why a network couldn't be read: an endpoint's failure in plain words, else the error's own. */
const unread = (e: unknown) => (fromEndpoint(e) && !reverted(e) ? WORDS_UNREAD : short(e))

async function journal(db: IDBDatabase): Promise<Journal | undefined> {
  const raw = await get<{ key: string; sealed?: Sealed; value?: Journal }>(db, 'settings', WORDS_SETTING)
  return raw && (await openRecord(db, 'settings', raw)).value
}
const save = async (db: IDBDatabase, value: Journal) => {
  await writeStrict(db, 'settings', [{ key: WORDS_SETTING, value }])
  watchers.forEach(f => f())
}

const watchers = new Set<() => void>()
/** Calls `f` each time this window's unfinished change starts, goes on or ends. */
export function watchWords(f: () => void) {
  watchers.add(f)
  return () => { watchers.delete(f) }
}

/** The networks a change isn't finished on, as this browser last saw them; none is asked. */
export const unfinishedWords = async (db: IDBDatabase) => (await journal(db))?.left

/** A network of the wallet, connected or not. */
export type Connected = { chain: number; local: Local } | { chain: number; error: string }

/** Every network of this build. */
export async function connectAll(db: IDBDatabase): Promise<Connected[]> {
  const chains = flatTestnets() ? [...FLAT_TESTNETS] : [(await stored(db)).chain]
  return Promise.all(chains.map(chain => connectFlat(flatTestnets() ? chain : undefined)
    .then(local => ({ chain, local }), (e: unknown) => ({ chain, error: unread(e) }))))
}

const managerKey = (material: Hex): Key => ({ profile: F, material, scope: zeroAddress, start: 0n, height: 0, rights: 3 })
const wordsKey = (material: Hex, safe: Address): Key => ({ profile: LEAN160_ID, material, scope: safe, start: 0n, height: 0, rights: TEAM_RIGHTS })

/** `known`: this browser has seen the wallet there, so an endpoint that shows nothing trails. */
async function placeOf(local: Local, genesis: Hex, known: boolean): Promise<Place> {
  const { client, chain } = local
  const { owner, safe } = await addresses(local, genesis)
  return whenShown(local, async () => {
    const blockNumber = await client.getBlockNumber()
    if (!isMemberCode(await client.getCode({ address: owner, blockNumber }) ?? '0x')) {
      if (known) throw new NotShownError(chain)
      const { head, plan, stamp, grantStamp } = flatBootstrap(chain, owner, F, genesis)
      return { local, owner, safe, block: blockNumber, there: false, root: { manager: genesis, plan, stamp, grantStamp }, head, wordsHead: EMPTY_HEAD, payment: zeroHash, pays: true, changes: 0n }
    }
    const at = { address: owner, abi: OWNER_ABI, blockNumber } as const
    const [{ root }, head, wordsHead, row, pays] = await Promise.all([
      readMember(local, owner, genesis, blockNumber),
      client.readContract({ ...at, functionName: 'head', args: [0n] }),
      client.readContract({ ...at, functionName: 'head', args: [WORDS_ROW >> 64n] }),
      client.readContract({ ...at, functionName: 'rowAt', args: [WORDS_ROW] }),
      client.readContract({ ...at, functionName: 'active', args: [LEAN160_ID] }),
    ])
    return { local, owner, safe, block: blockNumber, there: true, root, head, wordsHead, payment: row.key.material, pays, changes: head.writes - 1n }
  })
}

const othersAt = async ({ local, owner, safe, block }: Place) => otherKeys(local, owner, safe, block, await readDevices(local, owner, block))

const stateOf = (p: Place, to?: Hex, payment?: Hex): WordsState =>
  !p.there ? 'absent' : p.root.manager !== to ? 'old' : payment !== undefined && p.pays && p.payment !== payment ? 'half' : 'new'

/** With less than this left before its deadline, a request isn't sent any more: the whole change, or
 * the rest of one. The relayer asks for the same. */
const LEFT = { whole: 300n, rest: 60n }
/** Whether the signed requests of `part` still count on the network as it is now. `own`: for the
 * person's own account, which sends them itself, so up to the deadline. */
const usable = (part: Part, p: Place, state: WordsState, time: bigint, own = false) =>
  BigInt(part.deadline) >= time + (own ? 0n : state === 'half' ? LEFT.rest : LEFT.whole) && part.wordsHead === p.wordsHead.digest &&
  (state === 'half' || (!!part.change && part.from === p.root.manager && part.head === p.head.digest))

/** Until when (seconds) what was handed out of `part` for the person's own account can still be
 * sent on the network as it is now; undefined where it can't be any more. `state`: against the
 * part's own new words. */
const handedUntil = (part: Part | undefined, p: Place, state: WordsState, time: bigint) =>
  part?.handed && state !== 'new' && BigInt(part.handed) >= time && (part.handed !== part.deadline || usable(part, p, state, time, true)) ? part.handed : undefined

/** The networks of `read` where a handed-out change can still be sent, and the latest time of them, as the clock shows it. */
export function handedOn(networks: readonly WordsNetwork[]): { chains: number[]; at: string } | undefined {
  const on = networks.filter(n => n.handed !== undefined)
  if (!on.length) return undefined
  const last = on.map(n => Number(n.handed)).reduce((a, b) => Math.max(a, b))
  return { chains: on.map(n => n.chain), at: clockTime(new Date(last * 1000)) }
}

/** Every network as it is, against the unfinished change if there is one: this browser's own, or one
 * that shows because the networks have different words. `fresh`: for other new words than that one's. */
export async function readWords(env: Env, networks: Connected[], fresh = false): Promise<WordsRead> {
  const k = await stored(env.db)
  if (k.enrolling) throw new Refused(WORDS_CHANGE_REFUSED.setup)
  const j = await journal(env.db)
  const read = await Promise.all(networks.map(async n => {
    if ('error' in n) return n
    try {
      const place = await placeOf(n.local, k.manager, n.chain === k.chain)
      const others = place.there ? await othersAt(place) : undefined
      return { chain: n.chain, place, others, time: await blockTime(n.local.client) }
    } catch (e) {
      return { chain: n.chain, error: unread(e) }
    }
  }))
  // what was handed out for the own account, where its network can't be read: until its time, by this computer's clock
  const handedUnread = (chain: number) => {
    const handed = j?.parts.find(p => p.chain === chain)?.handed
    return handed !== undefined && BigInt(handed) >= BigInt(Math.floor(Date.now() / 1000)) ? { handed } : {}
  }
  const places = read.flatMap(r => 'place' in r ? [r.place] : [])
  if (!places.length) throw new Error((read[0] as { error: string }).error)
  const latest = places.reduce((a, b) => b.changes > a.changes ? b : a)
  const differ = latest.changes > 0n && places.some(p => !p.there || p.root.manager !== latest.root.manager)
  const { to, payment } = fresh ? {} as Partial<Journal> : j ?? { to: differ ? latest.root.manager : undefined, payment: undefined }
  const all: WordsNetwork[] = read.map(r => {
    if (!('place' in r)) return { ...r, ...handedUnread(r.chain) }
    const state = stateOf(r.place, to, payment)
    const kept = j?.parts.find(p => p.chain === r.chain)
    const part = fresh ? undefined : kept
    const handed = j && handedUntil(kept, r.place, stateOf(r.place, j.to, j.payment), r.time)
    return { chain: r.chain, state, first: r.place.changes === 0n, ...(r.place.there ? { key: r.place.root.manager, others: r.others } : {}),
      ...(state !== 'new' && part && usable(part, r.place, state, r.time) ? { ready: true } : {}), ...(handed ? { handed } : {}) }
  })
  // Other new words would leave what was handed out valid for the earlier ones: whoever sent it
  // would put a network under words that this change no longer knows.
  const out = handedOn(all)
  if (fresh && out) throw new Refused(WORDS_CHANGE_REFUSED.handed(out.chains.map(flatNetworkName).join(' and '), out.at))
  return {
    genesis: k.manager, safe: places[0].safe, ...(k.holder ? { holder: k.holder } : {}), places, to, payment,
    newest: j?.to ?? latest.root.manager,
    networks: all,
  }
}

/** Each network of `now` as its chain stands against new words `to` and their payment key,
 * whatever this browser still keeps of that change. */
export const standsAt = (now: WordsRead, to: Hex, payment?: Hex): WordsNetwork[] => now.networks.map(n => {
  const place = now.places.find(p => p.local.chain === n.chain)
  return place && n.state !== undefined ? { ...n, ready: undefined, state: stateOf(place, to, payment) } : n
})

/** Whether the old words are needed too: not where only the new ones' own key is missing. */
export const needsOld = (read: WordsRead) => read.networks.some(n => n.state === 'old' || n.state === 'absent')

const managerOf = async (manager: Core, seed: Uint8Array) => bytesToHex(await manager.call<Uint8Array>('openFlatManager', { seed, derivation: SAFE }))

/** The seed of the words to replace, which must manage the wallet on a network that is left. */
export async function takeOldWords(manager: Core, read: WordsRead, text: string): Promise<Uint8Array> {
  const seed = await typedSeed(manager, text)
  const from = await managerOf(manager, seed)
  if (from === read.to || !read.places.some(p => p.root.manager === from)) throw new Refused(WORDS_CHANGE_REFUSED.old)
  return seed
}

/** The seed of the new words, typed again for a change that isn't finished. */
export async function takeNewWords(manager: Core, read: WordsRead, text: string): Promise<Uint8Array> {
  const seed = await typedSeed(manager, text)
  const to = await managerOf(manager, seed)
  if (to !== read.to) throw new Refused(WORDS_CHANGE_REFUSED.other)
  const on = await replacedOn(read, to)
  if (on.length) throw new Refused(WORDS_CHANGE_REFUSED.typed(on.map(flatNetworkName).join(' and ')))
  return seed
}

/** 24 new words. Nothing holds them but who asked. */
export async function makeWords(manager: Core): Promise<{ seed: Uint8Array; words: string[] }> {
  const seed = crypto.getRandomValues(new Uint8Array(32))
  return { seed, words: await manager.call<string[]>('managerWords', { seed }) }
}

/** The networks that `old`'s keys and the new ones can sign for. */
const covered = (read: WordsRead, from: Hex | undefined, to: Hex, payment: Hex) => read.places.flatMap(place => {
  const state = stateOf(place, to, payment)
  return state === 'half' || (state !== 'new' && place.root.manager === from) ? [{ place, state }] : []
})

/** Signs the change of every network the words reach, and seals the requests. Nothing is sent. */
export async function signWords(env: Env, manager: Core, read: WordsRead, { old, next }: { old?: Uint8Array; next: Uint8Array }, step: (label: string) => void) {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const { db, core } = env
    step('Reading your new words')
    const to = await managerOf(manager, next)
    const payment = bytesToHex(await manager.call<Uint8Array>('openFlatWords', { seed: next }))
    const from = old && await managerOf(manager, old)
    if (from === to) throw new Refused(WORDS_CHANGE_REFUSED.same)
    const jobs = await Promise.all(covered(read, from, to, payment).map(async ({ place, state }) => {
      const { local, owner, safe, root, head, wordsHead } = place
      const deadline = await blockTime(local.client) + FLAT_DEADLINE_WINDOW
      const change = { ctx: context(local.chain, owner, root.plan, 0n, root.stamp), body: editBody(0n, head, managerKey(to), deadline) }
      const stamp = state === 'half' ? root.stamp : root.grantStamp(0n, head, managerKey(to))
      const words = { ctx: context(local.chain, owner, root.plan, 0n, stamp), body: editBody(WORDS_ROW, wordsHead, wordsKey(payment, safe), deadline) }
      return { place, state, deadline, change, words, proofs: { change: { grant: '0x', possession: '0x' }, words: { grant: '0x', possession: '0x' } } as Record<'change' | 'words', { grant: Hex; possession: Hex }> }
    }))
    if (!jobs.length) throw new Refused(WORDS_CHANGE_REFUSED.nothing)
    /** One proof by the key that is open, for every network that needs it. */
    const each = async (what: 'change' | 'words', proof: 'grant' | 'possession', publicKey: Hex, method: string, type?: 'leanSphincs160') => {
      for (const job of jobs) {
        if (what === 'change' && job.state === 'half') continue
        const { local: { chain }, safe } = job.place
        step(`Signing for ${flatNetworkName(chain)}`)
        const intent = { ...job[what], op: proof === 'grant' ? 1 : 2 }
        const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
        job.proofs[what][proof] = bytesToHex(await recordStatelessThen(
          db, core, { kind: 'flat', signer: 'member', publicKey, type }, digest, { kind: `flat-${proof}`, chain, detail: safe },
          records => manager.call<Uint8Array>(method, { ...intent, records })))
      }
    }
    if (old && from) {
      await managerOf(manager, old)
      await each('change', 'grant', from, 'flatSignGrant')
    }
    await managerOf(manager, next)
    await each('change', 'possession', to, 'flatManagerPossession')
    await each('words', 'grant', to, 'flatSignGrant')
    await manager.call('openFlatWords', { seed: next })
    await each('words', 'possession', payment, 'flatWordsPossession', 'leanSphincs160')
    await manager.call('forget')
    await keep(db, read, to, payment, jobs.map(({ place, state, deadline, proofs }) => ({
      chain: place.local.chain, from: place.root.manager, head: place.head.digest, wordsHead: place.wordsHead.digest, deadline: String(deadline),
      ...(state === 'half' ? {} : { change: proofs.change }), words: proofs.words,
    })))
  })
}

/** The networks where `manager` managed the wallet before and doesn't now. Only the relayer's list, or a
 * local chain's events, can say so: a network's rows show who manages it now. */
async function replacedOn(read: WordsRead, manager: Hex): Promise<number[]> {
  const url = flatRelayUrl()
  const was = await Promise.all(read.places.filter(p => p.there && p.root.manager !== manager).map(async ({ local: { client, chain }, owner }) => {
    if (url) {
      const list = await flatSigners(url, chain, manager)
      return list !== 'none' && list.members.some(m => isAddressEqual(m, owner)) ? [chain] : []
    }
    return (await client.getContractEvents({ address: owner, abi: SIGNER_ADDED, args: { account: owner, id: manager }, fromBlock: 0n })).length ? [chain] : []
  }))
  return was.flat()
}

/** Asks the phone to approve the change on `chain`, and seals its answer. It makes and shows the new
 * words for the first network, and signs for the same ones on the next while its app stays open. A
 * phone that lost those makes others: they are then the newest, and the networks that have the lost
 * ones are left behind. One that was set up again can offer words older than those in use. */
export async function askPhoneWords(env: Env, read: WordsRead, chain: number): Promise<WordsRead> {
  const place = read.places.find(p => p.local.chain === chain)
  if (!place) throw new Refused(WORDS_CHANGE_REFUSED.nothing)
  const { local, safe, root, head, wordsHead } = place
  const state = stateOf(place, read.to, read.payment)
  if (state === 'new') return read
  const deadline = await blockTime(local.client) + FLAT_DEADLINE_WINDOW
  const common = { chain, genesis: read.genesis, plan: root.plan, stamp: root.stamp, signer: { profile: 'leanSphincsF', material: root.manager }, deadline } as const
  const reply = await askPhone(env, signerRequest(state === 'half'
    ? { ...common, kind: 'grant', holder: 'words', profile: 'leanSphincs160', material: zeroHash, row: WORDS_ROW, head: wordsHead, retire: false, scope: safe, rights: TEAM_RIGHTS }
    : { ...common, kind: 'rotate', head, profile: 'leanSphincsF', words: wordsHead, safe }), undefined,
  root.manager === read.genesis ? undefined : compareKeys(flatNetworkName(chain), root.manager, read.newest))
  const proofs = reply.proofs.map(p => p.proof)
  const [to, payment] = [state === 'half' ? root.manager : reply.material!, reply.words!]
  if (to !== read.to) {
    const on = await replacedOn(read, to)
    if (on.length) throw new Refused(WORDS_CHANGE_REFUSED.replaced(on.map(flatNetworkName).join(' and ')))
  }
  const [change, words] = state === 'half' ? [undefined, proofs] : [proofs.slice(0, 2), proofs.slice(2)]
  await navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, () => keep(env.db, read, to, payment, [{
    chain, from: root.manager, head: head.digest, wordsHead: wordsHead.digest, deadline: String(deadline),
    ...(change ? { change: { grant: change[0], possession: change[1] } } : {}), words: { grant: words[0], possession: words[1] },
  }]))
  return { ...read, to, payment, newest: to }
}

/** Seals new signed requests, beside those of the same change that are still here. */
async function keep(db: IDBDatabase, read: WordsRead, to: Hex, payment: Hex, parts: Part[]) {
  const j = await journal(db)
  const same = j?.to === to ? j.parts : []
  const others = same.filter(p => !parts.some(q => q.chain === p.chain))
  // signed again for the same new words: what was handed out of the earlier requests stays valid until its own time
  const fresh = parts.map(q => {
    const handed = same.find(p => p.chain === q.chain)?.handed
    return handed === undefined ? q : { ...q, handed }
  })
  const done = read.places.filter(p => stateOf(p, to, payment) === 'new').map(p => p.local.chain)
  await save(db, { genesis: read.genesis, to, payment, parts: [...others, ...fresh], left: read.networks.map(n => n.chain).filter(c => !done.includes(c)) })
}

/** Remembers that a network's signed change was handed out for the person's own account: whoever
 * has it can send it until its deadline, also after the wallet was closed. */
async function handedOut(db: IDBDatabase, j: Journal, chain: number) {
  await navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const now = await journal(db)
    if (now?.to !== j.to) return
    const parts = now.parts.map(p => (p.chain === chain && p.handed !== p.deadline ? { ...p, handed: p.deadline } : p))
    if (parts.some((p, i) => p !== now.parts[i])) await save(db, { ...now, parts })
  })
}

/** Sends what is signed, one network after another. One that fails doesn't stop the next, and stays
 * in the list with why. `seen` gets each network as it turns out. */
export async function sendWords(env: Env, networks: Connected[], step: (label: string) => void, seen: (n: WordsNetwork) => void = () => {}): Promise<WordsNetwork[]> {
  return navigator.locks.request(SENDING, { mode: 'exclusive' }, async () => {
    const out: WordsNetwork[] = []
    const j = await journal(env.db)
    if (!j) return out
    for (const n of networks) {
      let result: WordsNetwork
      try {
        if ('error' in n) throw new Error(n.error)
        step(`Changing your words on ${flatNetworkName(n.chain)}`)
        const { state, place } = await deliver(n.local, j)
        result = { chain: n.chain, state, ...(state === 'new' ? { others: await othersAt(place).catch(() => undefined) } : {}) }
        await settle(env.db, j, result)
      } catch (e) {
        result = { chain: n.chain, error: short(e), ...(e instanceof RelayError && e.code ? { code: e.code } : {}) }
      }
      out.push(result)
      seen(result)
    }
    return out
  })
}

/** One network's part of the signed change for the person's own account (lib/own-manage.ts), on an
 * own connection: where keys are missing it hands the call out (OwnCallReady), and it settles the
 * network once its chain shows the new words. Nothing is signed here: where what was signed no
 * longer counts, it says so, and the change goes on from its start screen. */
export function ownWords(env: Env, local: Local) {
  if (!local.own) throw new Error('Expected a connection for the own account.')
  return navigator.locks.request(SENDING, { mode: 'exclusive' }, async () => {
    const j = await journal(env.db)
    // finished meanwhile, from elsewhere: the screen reads the chain before it shows anything as done
    if (!j) return
    const { state, place } = await deliver(local, j).catch(async e => {
      if (e instanceof OwnCallReady) await handedOut(env.db, j, local.chain)
      throw e
    })
    await settle(env.db, j, { chain: local.chain, state, ...(state === 'new' ? { others: await othersAt(place).catch(() => undefined) } : {}) })
    if (state !== 'new') throw new Refused(WORDS_CHANGE_REFUSED.ownStale(flatNetworkName(local.chain)))
  })
}

/** The missing keys of the change on one network, and how it stands after that. */
async function deliver(local: Local, j: Journal): Promise<{ state: WordsState; place: Place }> {
  const { chain } = local
  const part = j.parts.find(p => p.chain === chain)
  const url = local.own ? undefined : flatRelayUrl()
  for (let tries = 1; ; tries++) {
    const place = await placeOf(local, j.genesis, false)
    const state = stateOf(place, j.to, j.payment)
    if (state === 'new' || !part || !usable(part, place, state, await blockTime(local.client), !!local.own)) return { state, place }
    const { owner, safe } = place
    try {
      if (url) await wordsFlat(url, {
        chainId: chain, owner, safe, manager: j.genesis, next: j.to, deadline: part.deadline, ...part.change, words: { device: j.payment, ...part.words },
      })
      else await direct(place, state, j, part)
    } catch (e) {
      if (e instanceof OwnCallReady) throw e
      // Whoever sees the first half can send it alone, and the batch then has nothing to replace.
      // Only the second one is sent after that.
      if (url || tries > 1 || stateOf(await placeOf(local, j.genesis, false), j.to, j.payment) === state) throw e
      continue
    }
    return whenShown(local, async () => {
      const place = await placeOf(local, j.genesis, true)
      const state = stateOf(place, j.to, j.payment)
      if (state !== 'new') throw new NotShownError(chain)
      return { state, place }
    })
  }
}

/** Without a relayer: the creation where the wallet isn't there, and the keys that are missing. */
async function direct({ local, owner, safe, there, pays }: Place, state: WordsState, j: Journal, part: Part) {
  const edit = (row: bigint, key: Key, { grant, possession }: { grant: Hex; possession: Hex }) => ({ to: owner, value: 0n, data: encodeFunctionData({
    abi: OWNER_ABI, functionName: 'edit', args: [0n, row, key, { deadline: BigInt(part.deadline), proof: grant }, possession, 0n],
  }) })
  // the sending page reads no creation, so the own account sets no wallet up
  if (local.own && !there) throw new Refused(WORDS_CHANGE_REFUSED.ownAbsent(flatNetworkName(local.chain)))
  const { data } = await addresses(local, j.genesis)
  await sendFlatBatch(local, [
    ...(there ? [] : [{ to: FLAT_DEPLOYER, value: 0n, data }]),
    ...(state === 'half' ? [] : [edit(0n, managerKey(j.to), part.change!)]),
    ...(pays ? [edit(WORDS_ROW, wordsKey(j.payment, safe), part.words)] : []),
  ])
}

/** What one network's end means here: this browser forgets the old words once the wallet it opens has
 * new ones, and the change once no network is left. */
async function settle(db: IDBDatabase, j: Journal, { chain, state }: WordsNetwork) {
  if (state !== 'new') return
  await navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const k = await savedKeys(db)
    if (k?.chain === chain) await wordsChanged(db, { manager: j.to, payment: j.payment })
    const now = await journal(db)
    if (now?.to !== j.to) return
    const left = now.left.filter(c => c !== chain)
    if (left.length) await save(db, { ...now, left, parts: now.parts.filter(p => p.chain !== chain) })
    else {
      await remove(db, 'settings', WORDS_SETTING)
      watchers.forEach(f => f())
    }
  })
}
