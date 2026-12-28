// The devices that can pay from a wallet, as its owner on chain has them (flat-owner.ts, blockRow):
// each has a block of rows with every key it holds, for the wallet's own Safe and for shared ones.
// A row says nothing of what kind of device holds its key, or its name.

import { type Address, type Hex, hexToBytes, isAddressEqual, zeroAddress, zeroHash } from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { MULTICALL3 } from './chains'
import { blockTime } from './flat-deadline'
import { LEAN160_ID } from './flat-lean160'
import {
  BLOCK_ROWS, DEVICE_BLOCKS, type Env, type Local, OWNER_ABI, addresses, blockRow, checkedMember, registrationBlocks, stored, whenShown,
} from './flat-owner'
import type { PaymentType } from './signer-request'

export interface DeviceKey {
  row: bigint
  /** its registration: a key put in the same row later has another */
  stamp: Hex
  material: Hex
  /** missing for a one-time tree, or a type this wallet doesn't know */
  type?: PaymentType
  /** the one Safe it signs for; the zero address: any */
  safe: Address
  rights: number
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
  const rows = await client.multicall({
    contracts: places.map(({ row }) => ({ address: owner, abi: OWNER_ABI, functionName: 'rowAt' as const, args: [row] as const })),
    allowFailure: false, blockNumber: blockNumber ?? await client.getBlockNumber(), ...batchOf(testnet),
  })
  const devices: PayingDevice[] = []
  rows.forEach(({ key, stamp }, n) => {
    if (stamp === zeroHash) return
    const { block, row } = places[n]
    if (devices.at(-1)?.block !== block) devices.push({ block, keys: [] })
    const type = key.height === 0 ? TYPES[key.profile] : undefined
    devices.at(-1)!.keys.push({ row, stamp, material: key.material, ...(type ? { type } : {}), safe: key.scope, rights: key.rights })
  })
  return devices
}

/** Whether the device can pay from `safe`. */
export const paysFrom = (device: PayingDevice, safe: Address) =>
  device.keys.some(k => (k.rights & 8) !== 0 && (k.safe === zeroAddress || isAddressEqual(k.safe, safe)))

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
  /** this browser's or this phone's first */
  devices: ListedDevice[]
}

/** The devices that can pay from this browser's wallet, on its network, as the chain has them. */
export async function walletDevices(env: Env, local: Local): Promise<WalletDevices> {
  const k = await stored(env.db)
  if (k.enrolling) throw new Error('Confirm the wallet setup first.')
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  const { owner, safe } = await addresses(local, k.manager)
  const { devices, block } = await whenShown(local, async () => {
    const block = await local.client.getBlockNumber()
    await checkedMember(local, owner, k.manager, block)
    return { block, devices: await readDevices(local, owner, block) }
  })
  const blocks = await registrationBlocks(env.db, local, k, owner, block)
  const own = [k.publicKey, ...(k.teams ?? []).map(t => t.key?.publicKey)]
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
    chain: local.chain, safe, ...(k.holder ? { holder: k.holder } : {}),
    devices: listed.sort((a, b) => Number(b.mine) - Number(a.mine) || a.block - b.block),
  }
}
