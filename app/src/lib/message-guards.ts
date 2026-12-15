// What Winterlock checks in a message a site asks the member to sign (lib/dapp-ext.ts), in this
// browser, when the request arrives:
//   - refused, with its reason and no way past it:
//       typed data whose primary type is a Safe's own (SafeTx, SafeMessage, or SafeOp of Safe's
//       4337 module), whatever contract it names;
//       typed data that names one of the member's own accounts as the contract that checks it
//       (verifyingContract): the site's Safe, the member's other Safes, the owner contract;
//       a personal_sign whose bytes are a hash this browser knows for the member's accounts (a
//       transaction it signed or keeps, a digest its key signed), or that start like one of the
//       owner contract's own messages;
//   - warned, and held to sign: a personal_sign of 32 bytes, the length of a hash.
//
// The site hears why a request was refused (closeRefused: -32602, "Winterlock doesn't sign this:
// …", or a sentence of its own for the site's developers), unless the reason rests on what this browser knows: that an address other than the site's
// own Safe is the member's, or that a hash is one it signed. Then the site hears an ordinary
// rejection (4001), so that asking can't tell it which addresses and hashes are the member's. The
// site's own Safe is the address it is connected to: naming it tells the site nothing new (#81).
//
// Why: a Safe answers an app's EIP-1271 question about a hash with its owners' signatures of that
// hash as a SafeMessage (Safe's CompatibilityFallbackHandler). A Safe with the member's Safe as an
// owner asks it that question about its own SafeTx when it checks a contract signature. So typed
// data that is another Safe's transaction, signed here as a message, could count as the member's
// Safe's confirmation of that transaction.
//
// The owner contract's own messages (AdminOwner.sol: a slot setting, an update, a tree, a message)
// are not EIP-712 types. Each is keccak256 of ABI words whose first word is a domain word of its own
// (OWNER_DOMAINS), and this browser's key signs a site's hash only inside a message's digest (the
// core's adminMessageDigest). An EIP-712 hash is keccak256 of 0x1901 and two words, so no typed
// data hashes to one of them; personal_sign bytes in their form are refused all the same.

import { type Address, type Hex, bytesToHex, getAddress, isAddressEqual } from 'viem'
import { type MessageAccounts, type MessageCheck, checkTypedAccounts, personalBytes } from './dapp-message'
export { type MessageCheck, TEXTS, personalBytes } from './dapp-message'
import { joinedSafes } from './admin-join'
import { CODE, RpcFail, USER_REJECTED } from './dapp'
import type { Ask, Site } from './dapp-ext'
import { type DappTxRecord, type HeldRecord, type StatelessRecord, type UseRecord, all, getAdminDevice, setting } from './db'
import { noteRejected } from './quiet'
import { soloSafe } from './solo'

/** The first word of each of the owner contract's own messages (AdminOwner.sol; the core's
 * SLOT_DOMAIN, UPDATE_DOMAIN, TREE_DOMAIN and MESSAGE_DOMAIN): keccak256 of "Winterlock.owner.slot.v2",
 * ".update.v1", ".tree.v1" and ".message.v1". */
export const OWNER_DOMAINS: Hex[] = [
  '0xe08121938a3990a04d2dcd90d2c7926d8a0c03277465ab70f93c6d2b17d682e4',
  '0x063e6325ca3bcc3aa2243aab7d437c235d02f6987f2aaa720d0c12cc17633a00',
  '0x30af24ad8fc6629885e3754df8208ea74d61a763c4c53ddf7a188ca391b7ded4',
  '0x8160f159f7e9b3a2b056683d91123182ba9a8aaad7545487da29f367ce66e11a',
]

const HASH_SIGNED = 'These 32 bytes are the hash of a transaction this browser signed or holds for one of your Safes. Winterlock doesn’t sign such a hash as a message.'
const DIGEST_SIGNED = 'These 32 bytes are a hash this browser’s key signed for your Winterlock signer contract. Winterlock doesn’t sign such a hash as a message.'
const OWNER_FORM = 'These bytes have the form of your Winterlock signer contract’s own messages (a change of keys, a key tree or a Safe message). Winterlock signs those only on its own screens.'

/** The member's own accounts, each with what it is: the site's Safe, the owner contract, the
 * member's own Safe and the Safes they joined (on any chain: the addresses are the same on every
 * chain). `wallet`: whether the site's Safe is the member's own Safe. */
async function ownAccounts(db: IDBDatabase, safe: Address): Promise<MessageAccounts> {
  const out: MessageAccounts['accounts'] = [[getAddress(safe), 'site']]
  const dev = await getAdminDevice(db)
  const wallet = !!dev && isAddressEqual(soloSafe(getAddress(dev.owner)), safe)
  if (dev) {
    out.push([getAddress(dev.owner), 'owner'])
    out.push([soloSafe(getAddress(dev.owner)), 'wallet'])
  }
  for (const s of await joinedSafes(db)) out.push([getAddress(s.safe), 'joined'])
  return { accounts: out, wallet }
}

/** Why typed data is refused, or null. `td` is what typedMessage (lib/dapp-ext.ts) has read. */
export async function typedRefusal(db: IDBDatabase, safe: Address, td: { primaryType: string; domain?: { verifyingContract?: unknown } }): Promise<string | null> {
  return checkTypedAccounts(await ownAccounts(db, safe), td)?.refused ?? null
}

/** Why personal_sign's bytes are refused, or null. */
export async function bytesRefusal(db: IDBDatabase, bytes: Uint8Array): Promise<string | null> {
  if (bytes.length >= 32) {
    const first = bytesToHex(bytes.slice(0, 32))
    if (OWNER_DOMAINS.includes(first)) return OWNER_FORM
  }
  if (bytes.length !== 32) return null
  const h = bytesToHex(bytes)
  const same = (x: unknown) => typeof x === 'string' && x.toLowerCase() === h
  if ((await all<UseRecord>(db, 'uses')).some((u) => same(u.hash))) return HASH_SIGNED
  if ((await all<HeldRecord>(db, 'held')).some((r) => same(r.safeTxHash))) return HASH_SIGNED
  if ((await all<DappTxRecord>(db, 'dapp')).some((r) => same(r.safeTxHash))) return HASH_SIGNED
  if (await setting(db, `direct:${h}`)) return HASH_SIGNED
  if ((await all<StatelessRecord>(db, 'stateless')).some((r) => same(r.digest))) return DIGEST_SIGNED
  return null
}

/** The checks of a message request whose parameters lib/dapp-ext.ts has read and found sound. */
export async function messageCheck(db: IDBDatabase, site: Site, method: 'personal_sign' | 'eth_signTypedData_v4', ps: unknown[]): Promise<MessageCheck> {
  if (method === 'eth_signTypedData_v4') {
    const td = typeof ps[1] === 'string' ? JSON.parse(ps[1]) : ps[1]
    return checkTypedAccounts(await ownAccounts(db, site.safe), td) ?? {}
  }
  const bytes = personalBytes(ps, site.safe)
  const refused = await bytesRefusal(db, bytes)
  return { ...(refused ? { refused, ...(knownHere(refused) ? { privately: true as const } : {}) } : {}), ...(bytes.length === 32 ? { hashLike: true } : {}) }
}

/** Whether a refusal of personal_sign bytes rests on what this browser knows (a hash it signed or
 * holds), rather than on the bytes alone. */
const knownHere = (why: string) => why === HASH_SIGNED || why === DIGEST_SIGNED

/** The member closes a refused request (screens/message-guards.tsx), and the panel goes straight
 * on: no answer's screen, as the refusal has said what happens. A site that may hear the reason hears
 * why, with -32602 (`told`, or the reason). One refused for what this browser knows (`privately`) is
 * answered as the member's Reject is (4001, and one more rejection towards holding the site back,
 * lib/quiet.ts), so that the site can't tell them apart; but not noted as the member's answer. */
export function closeRefused(a: Ask, check: MessageCheck) {
  if (check.privately) {
    a.fail(new RpcFail(CODE.rejected, USER_REJECTED))
    noteRejected(a.origin)
    return
  }
  a.fail(new RpcFail(CODE.params, check.told ?? `Winterlock doesn’t sign this: ${check.refused}`))
}
