// The devices that can pay from a wallet, as its owner on chain has them (flat-owner.ts, blockRow):
// each has a block of rows with every key it holds, for the wallet's own Safe and for shared ones.
// A row says nothing of what kind of device holds its key, or its name.

import {
  type Address, type Hex, bytesToHex, encodeFunctionData, hexToBytes, isAddressEqual, zeroAddress, zeroHash,
} from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { MULTICALL3 } from './chains'
import { type Key as RowKey, NO_KEY, headAfter } from './flat-bootstrap'
import { FLAT_DEADLINE_WINDOW, blockTime } from './flat-deadline'
import { LEAN160_ID } from './flat-lean160'
import {
  type WordsPublic, BLOCK_ROWS, DEVICE_BLOCKS, type Env, FLAT_VAULT_LOCK, type Local, NO_WORDS, NotShownError, OWNER_ABI, RIGHTS, TEAM_RIGHTS, WORDS_ROW, addresses, blockRow, checkedMember, context, deviceRow, editBody, openManager,
  readMember, registrationBlocks, sendFlatBatch, stored, whenShown,
} from './flat-owner'
import { PHONE_STEP } from './flat-phone'
import { ASKS_AGAIN, flatRelayUrl, heldRefusal, removeFlat } from './flat-relay'
import { type Core, Refused, recordStatelessThen } from './keylog'
import { mayOwnSign } from './own-manage'
import { assertUnlocked } from './sealed'
import { askPhone } from './signer-exchange'
import { GUARDIAN_ROW, MAX_REMOVED, type PaymentType, signerRequest, signerStatements } from './signer-request'

export interface DeviceKey {
  row: bigint
  /** its registration: a key put in the same row later has another */
  stamp: Hex
  material: Hex
  /** missing for a one-time tree, or a type this wallet doesn't know */
  type?: PaymentType
  tree?: true
  /** the one Safe it signs for; the zero address: any */
  safe: Address
  rights: number
  /** The manager ended its type for good, which leaves the row as it was: nothing accepts this key. */
  ended?: true
}

export interface PayingDevice {
  block: number
  /** every live key of its block, by row; never empty */
  keys: DeviceKey[]
}

const TYPES: Record<string, PaymentType | undefined> = {
  [manifest.profiles.leanSphincsF.id]: 'leanSphincsF',
  [LEAN160_ID]: 'leanSphincs160',
}

/** The keys in these rows of `owner`, without the empty ones. A row says nothing about whether its
 * key's type is still allowed, so that is read too, at the same block. */
export async function keysAt({ client }: Pick<Local, 'client'>, owner: Address, blockNumber: bigint, rows: readonly { row: bigint; found: { key: RowKey; stamp: Hex } }[]): Promise<DeviceKey[]> {
  const live = rows.filter(({ found }) => found.stamp !== zeroHash)
  const profiles = [...new Set(live.map(({ found }) => found.key.profile))]
  const active = await Promise.all(profiles.map(id => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'active', args: [id], blockNumber })))
  return live.map(({ row, found: { key, stamp } }) => {
    const type = key.height === 0 ? TYPES[key.profile] : undefined
    return {
      row, stamp, material: key.material, ...(type ? { type } : {}), ...(key.profile === manifest.profiles.d6.id && key.height === 2 ? { tree: true as const } : {}), safe: key.scope, rights: key.rights,
      ...(active[profiles.indexOf(key.profile)] ? {} : { ended: true as const }),
    }
  })
}

/** How one eth_call reads many rows: through Multicall3 on the test networks, 256 at a time (about
 * 4 million gas); on a local chain, which doesn't have it, through viem's program in the call
 * itself, whose answer is limited to a contract's 24,576 bytes: 48 rows. */
const ROW_CALL_BYTES = 36
const batchOf = (testnet: boolean) => testnet
  ? { multicallAddress: MULTICALL3, batchSize: 256 * ROW_CALL_BYTES }
  : { deployless: true, batchSize: 48 * ROW_CALL_BYTES }

/** The devices of `owner` at one block, in the order of their blocks: every row of every block is
 * read. One that can't be read fails the whole, so a list is never short of a device. */
export async function readDevices({ client, testnet }: Pick<Local, 'client' | 'testnet'>, owner: Address, blockNumber?: bigint): Promise<PayingDevice[]> {
  const places = Array.from({ length: DEVICE_BLOCKS * BLOCK_ROWS }, (_, n) => {
    const block = Math.floor(n / BLOCK_ROWS)
    return { block, row: blockRow(block) + BigInt(n % BLOCK_ROWS) }
  })
  const at = blockNumber ?? await client.getBlockNumber()
  const rows = await client.multicall({
    contracts: places.map(({ row }) => ({ address: owner, abi: OWNER_ABI, functionName: 'rowAt' as const, args: [row] as const })),
    allowFailure: false, blockNumber: at, ...batchOf(testnet),
  })
  const devices: PayingDevice[] = []
  for (const key of await keysAt({ client }, owner, at, rows.map((found, n) => ({ row: places[n].row, found })))) {
    const { block } = places.find(({ row }) => row === key.row)!
    if (devices.at(-1)?.block !== block) devices.push({ block, keys: [] })
    devices.at(-1)!.keys.push(key)
  }
  return devices
}

/** What else has a key in a wallet, beside its words and its devices. */
export interface OtherKeys {
  /** someone who can reset it */
  guardian: boolean
  /** how many live keys this wallet didn't set up: in none of its places, or of another kind there */
  unknown: number
  /** The words that manage it are neither its first ones nor those this browser last knew. */
  changed?: true
}

/** Whether a wallet with the Safe `own` sets up a key like this one in its row. Who has a manager's
 * key can also put another there, for example one that may manage, and the count stays as it was. */
export function setUpHere({ row, type, tree, safe, rights }: DeviceKey, own: Address): boolean {
  const any = safe === zeroAddress
  const mine = isAddressEqual(safe, own)
  if (row === 0n) return type === 'leanSphincsF' && any && rights === 3
  if (row === GUARDIAN_ROW) return any && rights === 32
  if (row === WORDS_ROW) return type === 'leanSphincs160' && mine && rights === TEAM_RIGHTS
  const at = deviceRow(row)?.at
  if (at === 0) return !!type && mine && rights === RIGHTS
  if (at === 1) return !!tree && mine && rights === TEAM_RIGHTS
  return at !== undefined && !!type && !any && !mine && rights === TEAM_RIGHTS
}

/** How many live keys of `owner` this wallet didn't set up. `known`: every key in its places, read at
 * the same block. The contract counts its live rows, but can't list them: a higher count means a key
 * somewhere else. An equal one says only that there is none. */
export async function unknownKeys({ client }: Pick<Local, 'client'>, owner: Address, safe: Address, blockNumber: bigint, known: DeviceKey[]): Promise<number> {
  const count = Number(await client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowCount', blockNumber }))
  return Math.max(0, count - known.length) + known.filter(key => !setUpHere(key, safe)).length
}

/** The places of the keys that aren't a device's: the manager's, a guardian's and the words' own. */
export const SINGLE_ROWS = [0n, GUARDIAN_ROW, WORDS_ROW]
export async function singleKeys(local: Pick<Local, 'client'>, owner: Address, blockNumber: bigint): Promise<DeviceKey[]> {
  const rows = await Promise.all(SINGLE_ROWS.map(async row => ({
    row, found: await local.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row], blockNumber }),
  })))
  return keysAt(local, owner, blockNumber, rows)
}

/** The other keys of `owner`, whose `devices` were read at the same block. `first`: its first
 * manager's key; `words`: the keys of its words as this browser last knew them. */
export async function otherKeys(local: Pick<Local, 'client'>, owner: Address, safe: Address, blockNumber: bigint, devices: PayingDevice[],
  first?: Hex, words?: WordsPublic): Promise<OtherKeys> {
  const single = await singleKeys(local, owner, blockNumber)
  const at = (row: bigint) => single.find(k => k.row === row)
  const manager = at(0n)?.material
  const payment = at(WORDS_ROW)
  // Both change together, so another payment key beside the same manager isn't the words'.
  const swapped = !!words && manager === words.manager && !!payment && setUpHere(payment, safe) && !payment.ended && payment.material !== words.payment
  return {
    guardian: !!at(GUARDIAN_ROW),
    unknown: await unknownKeys(local, owner, safe, blockNumber, [...single, ...devices.flatMap(d => d.keys)]) + Number(swapped),
    ...(words && manager !== words.manager && manager !== first ? { changed: true as const } : {}),
  }
}

/** Whether the device can pay from `safe`. */
export const paysFrom = (device: PayingDevice, safe: Address) =>
  device.keys.some(k => !k.ended && (k.rights & 8) !== 0 && (k.safe === zeroAddress || isAddressEqual(k.safe, safe)))

/** The block a new device takes: the first with no live row. A block that still has one belongs to a
 * device whose removal isn't finished. Undefined once all are taken. */
export function freeBlock(devices: PayingDevice[]): number | undefined {
  const taken = new Set(devices.map(d => d.block))
  return Array.from({ length: DEVICE_BLOCKS }, (_, i) => i).find(i => !taken.has(i))
}

/** A device as the wallet's list shows it. */
export interface ListedDevice extends PayingDevice {
  /** it holds one of this record's keys: this browser, or the phone that holds this wallet's keys */
  mine: boolean
  /** its first key's check code: eight words that another screen shows for the same key */
  code: string
  /** when its first key was granted, in Unix seconds; missing where the wallet's history isn't read
   * that far, or was read before it kept registrations */
  added?: number
}

export interface WalletDevices {
  chain: number
  safe: Address
  /** the keys this record knows are on a phone */
  holder?: 'phone'
  /** this browser joined, without the wallet's words: it can't add or remove a device */
  joined?: true
  /** this browser's or this phone's first */
  devices: ListedDevice[]
  others: OtherKeys
}

/** The payment keys this record holds, or knows its phone holds. */
const ownKeys = (k: Awaited<ReturnType<typeof stored>>) => [k.publicKey, ...(k.teams ?? []).map(t => t.key?.publicKey)]

/** The devices that can pay from this browser's wallet, on its network, as the chain has them. */
export async function walletDevices(env: Env, local: Local): Promise<WalletDevices> {
  const k = await stored(env.db)
  if (k.enrolling) throw new Error('Confirm the wallet setup first.')
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  const { owner, safe } = await addresses(local, k.manager)
  const { devices, others, block } = await whenShown(local, async () => {
    const block = await local.client.getBlockNumber()
    await checkedMember(local, owner, k.manager, block)
    const devices = await readDevices(local, owner, block)
    return { block, devices, others: await otherKeys(local, owner, safe, block, devices, k.manager, 'joined' in k ? undefined : k.words) }
  })
  const blocks = await registrationBlocks(env.db, local, k, owner, block)
  const own = ownKeys(k)
  const listed = await Promise.all(devices.map(async (d): Promise<ListedDevice> => {
    const [{ material, stamp }] = d.keys
    // The list is whole without its dates.
    const at = blocks.get(stamp)
    const added = at === undefined ? undefined : await blockTime(local.client, at).then(Number, () => undefined)
    return {
      ...d, mine: d.keys.some(key => own.includes(key.material)),
      code: await env.core.call<string>('flatL160CheckCode', { material: hexToBytes(material) }),
      ...(added === undefined ? {} : { added }),
    }
  }))
  return {
    chain: local.chain, safe, ...(k.holder ? { holder: k.holder } : {}), ...('joined' in k ? { joined: true as const } : {}),
    devices: listed.sort((a, b) => Number(b.mine) - Number(a.mine) || a.block - b.block),
    others,
  }
}

/** Removals this open wallet has signed: asked again after a refusal, the same proofs are sent
 * again, so the phone isn't asked twice and the manager's key doesn't sign twice. */
const signedRemovals = new WeakMap<IDBDatabase, { at: string; deadline: bigint; proofs: Hex[] }>()
/** What a signed removal must have left to be sent again: the relayer wants 5 minutes. */
const REMOVAL_LEFT = 600n

/** Why a device's removal is refused before anything is signed. */
export const REMOVE_REFUSED = {
  mine: 'This device’s own keys can’t be removed here.',
  changed: 'This device’s keys changed since you opened the list. Open it again.',
}

/** End every key of the device `reviewed` on the wallet's network: its key for the wallet's own
 * Safe first, then the rest, at most four in a transaction. The manager's key signs here, or on the
 * phone. Stopped halfway it leaves the device in the list with the keys it still has, and asked
 * again it goes on with those. Done already, it signs nothing. */
export function removeDevice(env: Env, manager: Core, local: Local, reviewed: PayingDevice, step: (label: string) => void = () => {}) {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const { db, core } = env
    const { client, chain, relayer, testnet } = local
    if (!local.own && relayer !== flatRelayUrl()) throw new Error('The configured relayer changed.')
    const k = await stored(db)
    if ('joined' in k) throw new Refused(NO_WORDS)
    if (k.enrolling) throw new Error('Confirm the wallet setup first.')
    if (k.chain !== chain) throw new Error('This test profile belongs to a different local chain.')
    const { owner, safe } = await addresses(local, k.manager)
    const known = new Set(reviewed.keys.map(key => key.stamp))
    // the block the last removal landed in: nothing is read below it
    let landed = 0n
    // the manager key that is open: more than four keys take it once
    let opened: Hex | undefined
    for (;;) {
      const { block, member, root, keys } = await whenShown(local, async () => {
        const latest = await client.getBlockNumber()
        const block = latest > landed ? latest : landed
        const [read, devices] = await Promise.all([readMember(local, owner, k.manager, block), readDevices(local, owner, block)])
        return { block, ...read, keys: devices.find(d => d.block === reviewed.block)?.keys ?? [] }
      })
      if (!keys.length) return
      if (keys.some(key => ownKeys(k).includes(key.material))) throw new Refused(REMOVE_REFUSED.mine)
      if (keys.some(key => !known.has(key.stamp))) throw new Refused(REMOVE_REFUSED.changed)
      const part = keys.slice(0, MAX_REMOVED)
      const [head, time] = await Promise.all([
        client.readContract({ ...member, functionName: 'head', args: [1n] }), blockTime(client, block),
      ])
      const at = [chain, owner, root.stamp, head.digest, head.epoch, head.writes, ...part.map(key => key.row)].join(':')
      // A refusal whose Retry-After hasn't passed refuses again before any key signs.
      if (relayer && testnet) heldRefusal('/flat/remove', true, chain)
      let signed = signedRemovals.get(db)
      if (signed?.at !== at || signed.deadline < time + REMOVAL_LEFT) {
        // for the own account, a look at the chain signs nothing: the keys changed since (a part of
        // it landed, and more keys are left), or what was handed out hasn't been sent
        mayOwnSign(local, !!signed && signed.at !== at)
        const deadline = time + FLAT_DEADLINE_WINDOW
        const { plan, stamp } = root
        const ctx = context(chain, owner, plan, 0n, stamp)
        let on = head
        const intents = part.map(({ row }) => {
          const from = on
          on = headAfter(row, on, NO_KEY)
          return { ctx, op: 1, body: editBody(row, from, NO_KEY, deadline) }
        })
        const digests = await Promise.all(intents.map(intent => core.call<Uint8Array>('flatOperationDigest', intent)))
        const onchain = await client.readContract({ ...member, functionName: 'editDigest', args: [0n, part[0].row, NO_KEY, false, deadline] })
        if (onchain !== bytesToHex(digests[0])) throw new Error('The flat owner disagrees with the removal digest.')
        const proofs: Hex[] = []
        if (k.holder === 'phone') {
          const request = signerRequest({
            kind: 'remove', chain, genesis: k.manager, plan, stamp, signer: { profile: 'leanSphincsF', material: root.manager }, deadline, head,
            keys: part.map(({ row, material }) => ({ row, material })),
          })
          const statements = await signerStatements(core, request)
          if (statements.length !== digests.length || statements.some((s, i) => s.digest !== bytesToHex(digests[i])))
            throw new Error('The phone would sign something else than this review.')
          step(PHONE_STEP)
          proofs.push(...(await askPhone(env, request)).proofs.map(p => p.proof))
        } else {
          step('Signing the removal')
          if (opened !== root.manager) await openManager(db, manager, k, root)
          opened = root.manager
          for (const [i, intent] of intents.entries()) proofs.push(bytesToHex(await recordStatelessThen(
            db, core, { kind: 'flat', signer: 'member', publicKey: root.manager }, digests[i],
            { kind: 'flat-remove', chain, detail: safe },
            records => manager.call<Uint8Array>('flatSignGrant', { ...intent, records }),
          )))
        }
        assertUnlocked(db)
        signed = { at, deadline, proofs }
        signedRemovals.set(db, signed)
      }
      const { deadline, proofs } = signed
      step('Removing the device')
      if (relayer) {
        const hash = await removeFlat(relayer, {
          chainId: chain, owner, manager: k.manager, rows: part.map(key => String(key.row)), deadline: String(deadline), proofs,
        }, () => step(ASKS_AGAIN))
        if (hash) {
          // A public RPC can trail the relayer's node by a block or two.
          const receipt = testnet
            ? await client.waitForTransactionReceipt({ hash, timeout: 60_000 })
            : await client.getTransactionReceipt({ hash })
          if (receipt.status !== 'success' || receipt.transactionHash !== hash) throw new Error('Unexpected removal receipt.')
          landed = receipt.blockNumber
        }
      } else if (local.own) {
        // for the own account: the part as one call, which the flow hands out (OwnCallReady)
        const calls = part.map(({ row }, i) => ({ to: owner, value: 0n, data: encodeFunctionData({
          abi: OWNER_ABI, functionName: 'edit', args: [0n, row, NO_KEY, { deadline, proof: proofs[i] }, '0x', 0n],
        }) }))
        if (calls.length === 1) await local.send(owner, calls[0].data)
        else await sendFlatBatch(local, calls)
      } else for (const [i, { row }] of part.entries()) await local.send(owner, encodeFunctionData({
        abi: OWNER_ABI, functionName: 'edit', args: [0n, row, NO_KEY, { deadline, proof: proofs[i] }, '0x', 0n],
      }))
      // Only the chain says that a key is gone, whatever the relayer answered.
      await whenShown(local, async () => {
        const rows = await Promise.all(part.map(({ row }) => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })))
        if (rows.some(({ stamp }) => stamp !== zeroHash)) throw testnet ? new NotShownError(chain) : new Error('The removal isn’t on chain.')
      })
    }
  })
}
