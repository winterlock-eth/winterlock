// The wallets that recovery words belong to, on one network, for a browser that has nothing but the
// words. They give two keys: the manager's and their own payment key. A wallet made with them is at
// an address that follows from the first. Any other, one whose words were changed to these, is only
// found by its events, which the relayer keeps a list of (GET /signers/{chainId}/{id}), or at an
// address typed by hand.
//
// The list is a hint, and never the only source: whatever it says, each wallet here was read on
// chain, and a list that is behind or doesn't answer is told apart from one that has nothing.
// Reads only: no key signs, and nothing is written.
import { type Address, type Hex, bytesToHex, isAddressEqual, zeroAddress } from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { isMemberCode } from './chain'
import { SAFE } from './derivation'
import { flatMember } from './flat-address'
import { flatBootstrap } from './flat-bootstrap'
import { type DeviceKey, type PayingDevice, keysAt, readDevices } from './flat-devices'
import { type Local, NotShownError, OWNER_ABI, WORDS_ROW, addresses, readJoin, whenShown } from './flat-owner'
import { type SignersList, flatRelayUrl, flatSigners } from './flat-relay'
import type { Core } from './keylog'
import { reverted } from './rpc-errors'
import { SAFE_ABI } from './safe'
import type { SetupRefusal } from './safe-settings'
import { GUARDIAN_ROW } from './signer-request'

/** The two keys that recovery words give, as a row names them. */
export interface WordsKeys { manager: Hex; payment: Hex }

/** What the words are to a wallet:
 * - `live`: they manage it, and its Safe is as this wallet sets it up;
 * - `unfinished`: they manage it, but its Safe isn't there yet;
 * - `safe`: they manage its signer, but the Safe's signers or settings were changed (`refused`);
 * - `manager`: they don't manage it. They may have before, or `pays`, or `mine` says what they do. */
export type FoundState = 'live' | 'unfinished' | 'safe' | 'manager'

/** For a wallet that the words manage, where `opens` is false. */
export const CANT_OPEN = 'This wallet’s recovery words were changed, or it was recovered by a guardian. This version of Winterlock can show it, but can’t open it yet.'

export interface FoundWallet {
  owner: Address
  safe: Address
  state: FoundState
  /** Its address follows from the words. Where it doesn't and they have no key in it (`mine` is
   * empty), only the relayer's list says that they ever had one. */
  made: boolean
  /** The words manage it as they did from the start, with nothing changed about that since: a saved
   * wallet names its first manager, and readMember (flat-owner.ts) expects that one's registration.
   * Where this is false, this version can show the wallet and not open it (CANT_OPEN). */
  opens: boolean
  /** The words' own payment key pays from its Safe, also where the words don't manage it. */
  pays: boolean
  /** why its Safe isn't as this wallet sets it up: a setting, or other signers or another threshold */
  refused?: SetupRefusal | 'signers'
  /** the words' keys in it */
  mine: DeviceKey[]
  /** every device with a key; `paysFrom` (flat-devices.ts) says whether it can pay */
  devices: PayingDevice[]
  /** every other live key in the places this wallet uses: another manager (row 0), a guardian, the
   * payment key of other words. A key that another program put elsewhere isn't seen: the contract
   * can't list its rows. */
  others: DeviceKey[]
}

/** What the relayer's list could say: `complete`, up to the network's latest blocks; `behind`: more
 * wallets may follow; `none`: it keeps no list for this network; `unreachable`: it didn't answer. */
export type ListState = 'complete' | 'behind' | 'none' | 'unreachable'

export interface Found {
  chain: number
  /** the wallet that these words make, there or not */
  first: { owner: Address; safe: Address }
  /** those the words manage first */
  wallets: FoundWallet[]
  /** Only `complete` with no wallets means that there is none. */
  list: ListState
  /** the last block of the list, where there is one */
  scannedTo?: number
  /** With an address typed by hand, what it is: `own`, the Safe or the signer of a wallet these words
   * have a key in; `shared`, a Safe that such a signer is one owner of. Anyone can make one of those,
   * with their own signer beside it, so it is never shown as the user's wallet. */
  typed?: 'own' | 'shared' | 'none'
}

/** The two keys of the words behind `seed`. The manager's worker keeps both open until `forget`. */
export async function wordsKeys(manager: Core, seed: Uint8Array): Promise<WordsKeys> {
  return {
    manager: bytesToHex(await manager.call<Uint8Array>('openFlatManager', { seed, derivation: SAFE })),
    payment: bytesToHex(await manager.call<Uint8Array>('openFlatWords', { seed })),
  }
}

/** The relayer's list for both keys. It never fails the search. */
async function listed(chain: number, words: WordsKeys): Promise<{ list: ListState; members: Address[]; scannedTo?: number }> {
  const url = flatRelayUrl()
  if (!url) return { list: 'none', members: [] }
  const answers = await Promise.all([words.manager, words.payment].map(id => flatSigners(url, chain, id).catch(() => 'unreachable' as const)))
  const lists = answers.filter((a): a is SignersList => typeof a === 'object')
  return {
    list: answers.includes('unreachable') ? 'unreachable' : answers.includes('none') ? 'none' : lists.every(l => l.complete) ? 'complete' : 'behind',
    members: [...new Set(lists.flatMap(l => l.members))],
    ...(lists.length ? { scannedTo: Math.min(...lists.map(l => l.scannedTo)) } : {}),
  }
}

/** The wallets of the recovery words `words` on the network of `local`. `typed`: the address of a
 * Safe, or of its signer, that a user typed because the list has nothing or isn't up to date. */
export async function findWallets(local: Local, words: WordsKeys, typed?: Address): Promise<Found> {
  const { client, chain } = local
  const { list, members, scannedTo } = await listed(chain, words)
  const { owner, safe } = await addresses(local, words.manager)
  const profile = manifest.profiles.leanSphincsF.id as Hex
  const first = flatBootstrap(chain, owner, profile, words.manager)
  /** `wait`: for a wallet that the list has and this endpoint doesn't show yet. */
  const search = (wait: boolean) => whenShown(local, async (): Promise<Found> => {
    const blockNumber = await client.getBlockNumber()
    /** The manager key that the wallet's signer at `address` was made with, or undefined for any
     * other contract. The code alone doesn't show it: anyone can put the same code elsewhere, over
     * rows of their own. The address does, as it follows from that key and the code that ran first. */
    const genesisOf = async (address: Address): Promise<Hex | undefined> => {
      const code = await client.getCode({ address, blockNumber })
      if (!code || !isMemberCode(code)) return
      const genesis = `0x${code.slice(-64)}` as Hex
      return isAddressEqual(flatMember(genesis).owner, address) ? genesis : undefined
    }
    const read = async (member: Address, genesis: Hex): Promise<FoundWallet> => {
      const own = isAddressEqual(member, owner) ? safe : (await addresses(local, genesis)).safe
      const at = { address: member, abi: OWNER_ABI, blockNumber } as const
      const places = [0n, GUARDIAN_ROW, WORDS_ROW]
      const [rows, devices, there] = await Promise.all([
        Promise.all(places.map(row => client.readContract({ ...at, functionName: 'rowAt', args: [row] }))),
        readDevices(local, member, blockNumber),
        client.getCode({ address: own, blockNumber }),
      ])
      const single = await keysAt(local, member, blockNumber, rows.map((found, n) => ({ row: places[n], found })))
      const isManager = (k: DeviceKey) => !k.ended && k.type === 'leanSphincsF' && k.material === words.manager
      const isPayment = (k: DeviceKey) => !k.ended && k.type === 'leanSphincs160' && k.material === words.payment
      const mine = [...single, ...devices.flatMap(d => d.keys)].filter(k => isManager(k) || isPayment(k))
      const manages = mine.some(k => k.row === 0n && isManager(k) && (k.rights & 3) === 3)
      const pays = mine.some(k => (k.rights & 8) !== 0 && (k.safe === zeroAddress || isAddressEqual(k.safe, own)))
      let refused: FoundWallet['refused']
      if (there) {
        const now = await readJoin(local, own, member, blockNumber)
        refused = now.refused ?? (now.signer && now.owners!.length === 1 && now.threshold === 1 ? undefined : 'signers')
      }
      return {
        owner: member, safe: own, state: !manages ? 'manager' : !there ? 'unfinished' : refused ? 'safe' : 'live',
        made: isAddressEqual(member, owner), opens: manages && rows[0].stamp === first.stamp, pays, ...(refused ? { refused } : {}),
        mine, devices, others: single.filter(k => !mine.includes(k)),
      }
    }

    // Behind a typed address: a wallet's signer, or each signer of a Safe.
    const signers = async (address: Address): Promise<readonly Address[]> => {
      const code = await client.getCode({ address, blockNumber })
      if (!code || isMemberCode(code)) return []
      return client.readContract({ address, abi: SAFE_ABI, functionName: 'getOwners', blockNumber })
        .catch((e: unknown) => { if (reverted(e)) return []; throw e })
    }
    const behind = typed && [typed, ...await signers(typed)]
    const wallets: FoundWallet[] = []
    for (const member of new Set([owner, ...members, ...behind ?? []])) {
      const genesis = await genesisOf(member)
      if (!genesis) {
        // The list read further than this endpoint did. Otherwise the block with it was replaced.
        if (wait && members.includes(member) && blockNumber < BigInt(scannedTo!) && !await client.getCode({ address: member, blockNumber })) throw new NotShownError(chain)
        continue
      }
      const wallet = await read(member, genesis)
      // One without a key of these words is theirs from before, by its address or the list. A wallet
      // whose first manager is named as their payment key's hash isn't: no key signs for that.
      if (wallet.mine.length || wallet.made || (members.includes(member) && genesis !== words.payment)) wallets.push(wallet)
    }
    const kindOf = (address: Address, behind: readonly Address[]): Found['typed'] => {
      const theirs = wallets.filter(w => w.mine.length > 0)
      if (theirs.some(w => isAddressEqual(w.owner, address) || isAddressEqual(w.safe, address))) return 'own'
      return theirs.some(w => behind.includes(w.owner)) ? 'shared' : 'none'
    }
    const order: FoundState[] = ['live', 'unfinished', 'safe', 'manager']
    return {
      chain, first: { owner, safe }, list, ...(scannedTo === undefined ? {} : { scannedTo }),
      wallets: wallets.sort((a, b) => order.indexOf(a.state) - order.indexOf(b.state) || Number(b.made) - Number(a.made)),
      ...(typed && behind ? { typed: kindOf(typed, behind) } : {}),
    }
  })
  try {
    return await search(true)
  } catch (e) {
    // A lagging endpoint, which whenShown gave up on, is the cause of its error.
    if (!(e instanceof NotShownError) || e.cause) throw e
    return { ...await search(false), list: 'behind' }
  }
}
