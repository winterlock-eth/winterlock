// Joining a Safe with this browser's key under an AdminOwner: once the Safe lists the owner, the
// browser makes a key tree for the Safe and enrols it with its slot's key. On a chain where the
// owner doesn't exist yet, or hasn't applied every admin operation the app holds, the relayer pays
// for the whole setup in one transaction (relayer/src/setup.ts) and adds it to the Safe's next
// transaction through it.
//
// The tree and the enroll call are recorded before the relayer sees them and are sent again as
// they are: a tree made again (with a new salt) after its enrolment went out would never be the
// enrolled one.
//
// The member's own Safe (lib/solo.ts) may not exist yet: then the setup creates it first, and the
// tree starts at its nonce 0.

import { type Address, bytesToHex, getAddress, hexToBytes, isAddressEqual } from 'viem'
import { derivation, treeDerivation } from './derivation'
import { readAdminTree, readOwner, sameKey } from './admin-chain'
import { carryFor } from './admin-apply'
import { type Ctx, ownerCodeOf, safeState } from './chain'
import { chainEnabled, enabledChains } from './chains'
import { type AdminDeviceRecord, type Hex, type TreeRecord, all, putSetting, putTree, setting, treeId, treesFor, txDeviceOf } from './db'
import { phoneTree, requireCompanion } from './companion'
import { TREE_HEIGHT, type Step } from './flows'
import { type Core, recordStatelessThen } from './keylog'
import { type SetupView, askSetup, setupStatus } from './relayer'
import { factoryProblem, isSoloSafe, soloCreation, soloSafe } from './solo'
import { syncWatch } from './waiting-badge'

interface Env {
  db: IDBDatabase
  core: Core
}

/** Where a Safe stands for this browser on one chain. */
export type JoinState =
  | { kind: 'not-listed' }
  | { kind: 'removed' }
  | { kind: 'joined'; tree: TreeRecord }
  | { kind: 'setup'; setup: SetupView }
  | { kind: 'ready' }

/** The Safes this browser has joined or is joining. */
export interface JoinedSafe {
  chain: number
  safe: Address
  at: number
  /** the member's own 1-of-1 Safe (lib/solo.ts) */
  solo?: boolean
  /** the name the member gave it in the switcher; none: its own ("Safe", "Winterlock Wallet") */
  name?: string
  /** left out of the switcher's list, where "Show all" shows it again */
  hidden?: boolean
  /** when it was last chosen (lib/current.ts): the switcher lists the Safes used last first */
  used?: number
}

/** What the member changes of a Safe in the list (updateSafe); a field set to undefined goes. */
export type SafeChange = Partial<Pick<JoinedSafe, 'name' | 'hidden' | 'used'>>

// Keep records for disabled networks intact when this build joins another Safe.
async function savedSafes(db: IDBDatabase): Promise<JoinedSafe[]> {
  return (await setting<JoinedSafe[] | null>(db, 'adminSafes')) ?? []
}

export async function joinedSafes(db: IDBDatabase): Promise<JoinedSafe[]> {
  return (await savedSafes(db)).filter((s) => chainEnabled(s.chain))
}

/** The chains this browser uses: those of its Safes and its wallet (joinedSafes), and of its key
 * trees. Settings tests their endpoints as it opens; another chain's only when asked. */
export async function chainsInUse(db: IDBDatabase): Promise<Set<number>> {
  const [safes, trees] = await Promise.all([joinedSafes(db), all<TreeRecord>(db, 'trees')])
  return new Set([...safes.map((s) => s.chain), ...trees.map((t) => t.chain)])
}

/** The writes of the list, one after another: each reads the list the one before it wrote, so two
 * changes at once (a Safe joined while another is renamed or chosen) both stay. */
let writes: Promise<unknown> = Promise.resolve()
const watchers = new Set<() => void>()

/** Calls `f` after each change to the list (a Safe added, renamed, hidden or chosen), so a screen
 * already open shows a new name at once (#145); returns the way to stop. */
export function watchSafes(f: () => void): () => void {
  watchers.add(f)
  return () => watchers.delete(f)
}

/** Changes the list (`edit` gives the new one, or null for no write), after the writes before it. */
function editSafes(db: IDBDatabase, edit: (list: JoinedSafe[]) => JoinedSafe[] | null): Promise<void> {
  const run = writes.then(async () => {
    const next = edit(await savedSafes(db))
    if (!next) return
    await putSetting(db, 'adminSafes', next)
    for (const f of watchers) f()
  })
  writes = run.catch(() => {})
  return run
}

export async function addSafe(db: IDBDatabase, chain: number, safe: Address, solo = false) {
  if (!chainEnabled(chain)) throw new Error(`This app doesn’t use chain ${chain}.`)
  await editSafes(db, (list) => (list.some((s) => s.chain === chain && isAddressEqual(s.safe, safe)) ? null : [...list, { chain, safe: getAddress(safe), at: Date.now(), ...(solo ? { solo: true } : {}) }]))
}

/** Changes a Safe of the list (`change`): its name, whether it is hidden, when it was used. A Safe
 * not in the list is left alone. A new name or a Safe hidden or shown again goes to the toolbar
 * icon's count too (lib/waiting-badge.ts): a hidden Safe's queues aren't read in the background,
 * and a notification names a Safe as it is called now. */
export async function updateSafe(db: IDBDatabase, chain: number, safe: Address, change: SafeChange): Promise<void> {
  await editSafes(db, (list) => {
    const at = list.findIndex((s) => s.chain === chain && isAddressEqual(s.safe, safe))
    if (at < 0) return null
    const next = { ...list[at], ...change }
    for (const k of Object.keys(change) as (keyof SafeChange)[]) if (change[k] === undefined) delete next[k]
    return list.map((s, i) => (i === at ? next : s))
  })
  if ('name' in change || 'hidden' in change) syncWatch(db).catch(() => {})
}

/** The member's own Safe (lib/solo.ts) in their list, on `chain` (the first chain this app serves
 * unless the member picked another): its address is known before it exists, the same on every
 * chain, and its screen is where it is created. */
export async function addOwnSafe(db: IDBDatabase, owner: Address, chain: number = enabledChains()[0].id): Promise<{ chain: number; safe: Address }> {
  const safe = soloSafe(owner)
  await addSafe(db, chain, safe, true)
  return { chain, safe }
}

/** Whether the Safe is deployed on the chain. */
export async function deployed(ctx: Ctx, safe: Address): Promise<boolean> {
  const code = await ctx.client.getCode({ address: safe })
  return !!code && code !== '0x'
}

const pendingKey = (chain: number, safe: Address) => `adminSetup:${chain}:${safe.toLowerCase()}`

/** This device's trees for the Safe, under its slot and setting; the newest last. */
export async function myTrees(db: IDBDatabase, dev: AdminDeviceRecord, chain: number, safe: Address): Promise<TreeRecord[]> {
  return (await treesFor(db, chain, safe)).filter((t) => t.device === dev.slot && t.generation === dev.setting && isAddressEqual(t.owner, dev.owner))
}

/** A phone can approve its first keys during pairing, before the wallet is deployed. */
export async function hasPhoneEnrollment(db: IDBDatabase, dev: AdminDeviceRecord, chain: number, safe: Address): Promise<boolean> {
  return txDeviceOf(dev) === 'phone' && !!(await myTrees(db, dev, chain, safe)).at(-1)?.phoneEnroll
}

/** What this browser has on the Safe now: one read of the chain and of the relayer. */
export async function joinState(env: Env, dev: AdminDeviceRecord, ctx: Ctx, safe: Address): Promise<JoinState> {
  const chain = ctx.chain.id
  if (!(await deployed(ctx, safe))) {
    if (!isSoloSafe(safe, getAddress(dev.owner))) throw new Error(`There is no Safe at ${safe} on ${ctx.chain.name}.`)
    return (await pendingSetup(env, chain, safe)) ?? { kind: 'ready' }
  }
  const s = await safeState(ctx, safe)
  if (!s.owners.some((o) => isAddressEqual(o, dev.owner))) return { kind: 'not-listed' }
  const st = await readOwner(ctx, env.core, dev.owner)
  if (st.exists && st.counter >= dev.setting) {
    const slot = st.slots[dev.slot]
    if (!slot || slot.setting !== dev.setting || !sameKey(slot.key, { verifier: slot.key.verifier, key: dev.publicKey })) return { kind: 'removed' }
    const onchain = await readAdminTree(ctx, env.core, dev.owner, safe, dev.slot)
    if (onchain && onchain.setting === dev.setting) {
      const tree = (await myTrees(env.db, dev, chain, safe)).find((t) => t.root.toLowerCase().startsWith(onchain.root.toLowerCase()))
      if (tree) return { kind: 'joined', tree }
    }
  }
  return (await pendingSetup(env, chain, safe)) ?? { kind: 'ready' }
}

/** A setup asked for: its state, refused ones included (they may be asked for again). */
export async function pendingSetup(env: Env, chain: number, safe: Address): Promise<{ kind: 'setup'; setup: SetupView } | null> {
  const pending = await setting<{ id: Hex; relayer: string } | null>(env.db, pendingKey(chain, safe))
  return pending ? { kind: 'setup', setup: await setupStatus(pending.relayer, pending.id) } : null
}

/** The relayer's setup for this browser on the Safe while it is still under way (waiting or sent),
 * if one is: until the relayer counts it as included, it doesn't count its gas as the Safe's debt
 * either, and a quote then would leave it out. */
export async function setupUnderWay(env: Env, chain: number, safe: Address): Promise<SetupView | null> {
  const st = await pendingSetup(env, chain, safe)
  return st?.kind === 'setup' && (st.setup.status === 'waiting' || st.setup.status === 'sent') ? st.setup : null
}

/** Follows a setup until this browser's tree is on the chain and the relayer counts the setup as
 * included, until the relayer refuses it, or for five minutes. */
export async function untilJoined(env: Env, dev: AdminDeviceRecord, ctx: Ctx, safe: Address, step: Step, signal?: AbortSignal): Promise<JoinState> {
  let st = await joinState(env, dev, ctx, safe)
  for (let i = 0; i < 100; i++) {
    const going = st.kind === 'setup' && st.setup.status !== 'refused' ? st.setup : st.kind === 'joined' ? await setupUnderWay(env, ctx.chain.id, safe) : null
    if (!going || signal?.aborted) break
    step(going.status === 'included' ? 'Set up: reading the chain' : going.status === 'sent' ? 'The relayer sent the setup: waiting for a block' : 'The relayer sends the setup shortly')
    await new Promise((ok) => setTimeout(ok, 3000))
    st = await joinState(env, dev, ctx, safe)
  }
  return st
}

/**
 * Asks the relayer to set this browser up on the Safe: the tree (made and recorded first, or the
 * one recorded), its enroll call (recorded), and the admin operations the chain is missing.
 */
export async function askToJoin(env: Env, dev: AdminDeviceRecord, ctx: Ctx, safe: Address, step: Step): Promise<SetupView> {
  const chain = ctx.chain.id
  safe = getAddress(safe)
  // the member's own Safe, not deployed yet: the relayer creates it with the setup
  const create = !(await deployed(ctx, safe))
  if (create && !isSoloSafe(safe, getAddress(dev.owner))) throw new Error(`There is no Safe at ${safe} on ${ctx.chain.name}.`)
  if (create) {
    const problem = await factoryProblem(ctx)
    if (problem) throw new Error(problem)
  }
  const s = create ? { nonce: 0, owners: [getAddress(dev.owner)] } : await safeState(ctx, safe)
  if (!s.owners.some((o) => isAddressEqual(o, dev.owner))) throw new Error('The Safe doesn’t list your Winterlock signer yet.')
  let tree = (await myTrees(env.db, dev, chain, safe)).at(-1)
  const phone = txDeviceOf(dev) !== 'browser'
  if (phone) {
    requireCompanion(dev)
    if (!tree) {
      step('Scan the offline phone’s key tree')
      tree = await phoneTree(env.db, dev, chain, safe, s.nonce)
      await putTree(env.db, tree)
    }
    if (!tree.phoneEnroll) throw new Error('The offline tree certificate is missing. Pair the phone again.')
  }
  if (!tree) tree = await buildBrowserTree(env, dev, chain, safe, s.nonce, step)
  // the member's own Safe is listed as theirs whether this setup creates it or it exists already
  // (Find your Safes opens this flow for it)
  await addSafe(env.db, chain, safe, isSoloSafe(safe, getAddress(dev.owner)))

  const enroll = await enrollment(env, dev, tree, step)

  step('Reading your Winterlock signer on this chain')
  // this browser's operations, with those its owner's other browsers handed to the relayer (#28):
  // one paired before this one may not be on this chain yet. The setup carries them as a hand-in
  // does (carryFor): this browser's only while the owner below each is the one it was planned on,
  // marked carried before the request leaves.
  const c = await carryFor(env, getAddress(dev.owner), dev.firstAdmin, ctx.chain, {})
  const url = c.url
  const operations = c.ops.map((o) => o.call!)
  if (c.stopped && c.stopped.number <= dev.setting) throw c.stopped
  if (c.st.counter + operations.length < dev.setting) throw new Error(`This browser lacks the signed admin operations ${c.st.counter + operations.length + 1} to ${dev.setting}, which this chain hasn’t applied yet.`)

  step(create ? 'Asking the relayer to create your Winterlock Wallet and set up your Winterlock signer on it' : 'Asking the relayer to set up your Winterlock signer on this Safe')
  return submitEnrollment(env, dev, chain, safe, url, enroll, operations, create)
}

/** The first enrolment and later renewals use the same durable tree and certificate records. */
export async function buildBrowserTree(env: Env, dev: AdminDeviceRecord, chain: number, safe: Address, start: number, step: Step): Promise<TreeRecord> {
  if (txDeviceOf(dev) !== 'browser') throw new Error('Offline keys cannot sign in this browser.')
  if (!dev.seed) throw new Error('This browser has no signing key.')
  const salt = crypto.getRandomValues(new Uint8Array(32))
  const path = derivation(dev.deviceDerivation)
  const built = await env.core.call<{ cache: Uint8Array; root: Uint8Array }>(
    'adminBuildTree',
    { seed: hexToBytes(dev.seed), derivation: path, chain, owner: hexToBytes(dev.owner), safe: hexToBytes(safe), slot: dev.slot, setting: dev.setting, start, salt, height: TREE_HEIGHT },
    (done, total) => step('Making a key tree for this Safe', { done, total }),
  )
  const tree = {
    id: treeId(chain, safe, bytesToHex(built.root)),
    derivation: path,
    chain,
    safe,
    owner: dev.owner,
    device: dev.slot,
    generation: dev.setting,
    start,
    height: TREE_HEIGHT,
    salt: bytesToHex(salt),
    root: bytesToHex(built.root),
    cache: bytesToHex(built.cache),
    createdAt: Date.now(),
    relayerFirst: true,
  }
  salt.fill(0)
  await putTree(env.db, tree)
  return tree
}

export async function enrollment(env: Env, dev: AdminDeviceRecord, tree: TreeRecord, step: Step): Promise<Hex> {
  const phone = txDeviceOf(dev) !== 'browser'
  const { chain, safe } = tree
  const path = treeDerivation(dev, tree)
  const key = `enroll:${tree.id}`
  let enroll = phone ? tree.phoneEnroll : await setting<Hex | null>(env.db, key)
  if (!enroll) {
    const { seed, keptLeaves } = dev
    if (phone || !seed || !keptLeaves) throw new Error('This browser cannot sign a tree for this profile.')
    step('This browser’s key signs the key tree')
    const at = { chain, owner: hexToBytes(dev.owner), safe: hexToBytes(safe), slot: dev.slot, setting: dev.setting, root: hexToBytes(tree.root), height: tree.height, start: tree.start }
    const digest = await env.core.call<Uint8Array>('adminEnrollDigest', at)
    enroll = bytesToHex(
      await recordStatelessThen(
        env.db,
        env.core,
        dev,
        digest,
        { kind: 'tree-cert', chain, detail: `${safe} slot ${dev.slot} setting ${dev.setting} root ${tree.root} start ${tree.start} height ${tree.height}` },
        (records) => env.core.call<Uint8Array>('adminEnrollCall', { derivation: path, seed: hexToBytes(seed), keptLeaves: hexToBytes(keptLeaves), publicKey: hexToBytes(dev.publicKey), ...at, records }),
      ),
    ) as Hex
    await putSetting(env.db, key, enroll)
  }
  return enroll
}

export async function submitEnrollment(env: Env, dev: AdminDeviceRecord, chain: number, safe: Address, url: string, enroll: Hex, operations: Hex[], create: boolean): Promise<SetupView> {
  const setup = await askSetup(url, { chainId: chain, safe, firstAdmin: dev.firstAdmin, ownerCode: await ownerCodeOf(env.core), operations, enroll, ...(create ? { safeCreation: soloCreation(getAddress(dev.owner)) } : {}) })
  await putSetting(env.db, pendingKey(chain, safe), { id: setup.id, relayer: url })
  return setup
}
