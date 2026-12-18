// The checks on a transfer's recipient in the Send screen, before anything is signed, and the
// member's small address book. All of it is local: the member's own records in this profile's
// database, the Safe's earlier transfers from the relayer's queue (which already holds them) or
// from the host Send runs in, and reads of the chain for the recipient's code (and, for tokens,
// whether it answers as a wallet).
//
//   - a token sent to its own contract is refused: most tokens keep it there for good
//   - an address that only looks like one the member knows (a look-alike, below) needs "hold to
//     send anyway"
//   - a first transfer to an address gets a notice, with a way to add it to the address book
//   - a recipient with code is judged by whether it can handle what is sent (recipient-wallets.ts):
//     ETH it doesn't take is refused, and tokens or ETH to a contract the app doesn't recognise as
//     a wallet get a warning and "hold to send anyway"; a token's contract is named as one
//   - a recipient with no code on the network sent on that is a contract on another of the build's
//     networks gets a warning under the address (contractElsewhere, below)
//
// Apart from the two refusals, these are warnings only. An address that passes them is not thereby
// checked in any other way.
//
// The screens show an address in groups of 4 hex digits, the first 8 and the last 8 in bold
// (addressGroups): the parts to compare first. The look-alike warning says how many characters a
// look-alike shares at each end, or that all the bold ones are the same (howAlike), above both
// addresses with the characters that differ marked; the check itself fires from 3 at each end. It
// compares them case aside, and the comparison shows them in lower case: the checksum's capitals
// would look like differences.
//
// Storage, in the settings store (each profile has its own database):
//   addressbook:<address>   an entry of the address book: { address, name, at, contract? }
//   recipients:<address>    a recipient of a transfer signed here: { address, chain, safe, at }

import { type Address, type Hex, getAddress } from 'viem'
import { buildNetworks, readCtx, shownAs } from './account-networks'
import { type JoinedSafe, joinedSafes } from './safe-list'
import { chainById } from './chains'
import { type Ctx, safeState } from './chain'
import { type TokenAt, type WalletKind, hasCode, isDelegation, recogniseWallet, tokenAt } from './recipient-wallets'
import { type BookEntry, type LookAlike, addressBook, lookAlike, putBookEntry, sentTo } from './recipient-book'
import { type Env, payees } from './flows'
import { Refused } from './keylog'
import { queuesFor } from './queues'
import { decode, fromService } from './safe'
import { soloSafe } from './solo'
import { accountName } from './wallet-view'

export * from './recipient-book'

/** One of the person's own accounts as Send names it: their Winterlock Wallet, a Safe they joined. */
export interface OwnAccount {
  address: Address
  name: string
}

/** The person's own accounts, as the host Send runs in knows them: the recipient checks name them
 * (knownAddresses) and Send's address book lists them (screens/recipients.tsx, ownRows). */
export interface OwnAccounts {
  /** their Winterlock Wallet, named so wherever it shows; null where they have none */
  wallet: Address | null
  /** the contract that signs for it, named in the checks only */
  signer?: Address
  /** their accounts on each network, the wallet among them where it is listed: the name given it,
   * if any, and whether the switcher's list leaves it out */
  accounts: readonly { chain: number; address: Address; name?: string; hidden?: boolean }[]
}

/** Whether `a` is the person's Winterlock Wallet. */
export const isOwnWallet = (own: OwnAccounts, a: string): boolean => !!own.wallet && a.toLowerCase() === own.wallet.toLowerCase()

/** The own accounts of the member whose signer contract is `owner` (none: no Winterlock Wallet),
 * with the Safes joined here: what the catalog knows. */
export function joinedOwn(owner: Address | null, joined: readonly JoinedSafe[]): OwnAccounts {
  return {
    wallet: owner ? soloSafe(owner) : null,
    ...(owner ? { signer: getAddress(owner) } : {}),
    accounts: joined.map((s) => ({ chain: s.chain, address: getAddress(s.safe), ...(s.name ? { name: s.name } : {}), ...(s.hidden ? { hidden: true } : {}) })),
  }
}

/** Send's own accounts for a transfer on `chain` from `from`: `here`, the address book's rows of
 * them (the accounts on the chain but `from` and those the switcher's list leaves out, the
 * Winterlock Wallet first where it isn't listed there, as the switcher names it); `every`, all of
 * them for the name over an address (recipientName), the chain's names first. */
export function ownRows(own: OwnAccounts, chain: number, from: Address): { here: OwnAccount[]; every: OwnAccount[] } {
  const same = (a: string, b: string) => a.toLowerCase() === b.toLowerCase()
  const name = (s: OwnAccounts['accounts'][number]) => accountName(isOwnWallet(own, s.address), s.name)
  const listed = own.accounts.filter((s) => s.chain === chain && !s.hidden && !same(s.address, from))
  const wallet = own.wallet && !own.accounts.some((s) => s.chain === chain && isOwnWallet(own, s.address)) && !isOwnWallet(own, from) ? getAddress(own.wallet) : null
  const here: OwnAccount[] = [...(wallet ? [{ address: wallet, name: accountName(true) }] : []), ...listed.map((s) => ({ address: getAddress(s.address), name: name(s) }))]
  const every: OwnAccount[] = [
    ...own.accounts.filter((s) => s.chain === chain).map((s) => ({ address: getAddress(s.address), name: name(s) })),
    ...(own.wallet ? [{ address: getAddress(own.wallet), name: accountName(true) }] : []),
    ...own.accounts.filter((s) => s.chain !== chain).map((s) => ({ address: getAddress(s.address), name: name(s) })),
  ]
  return { here, every }
}

/** What Send shows over the address "To" holds (screens/recipients.tsx, ToRecipient): the name of
 * one of the person's own accounts, else the address book's, '' for an entry without one; null
 * where neither knows the address, and the hint to add it to the address book shows. */
export function recipientName(to: string, own: readonly OwnAccount[], book: readonly BookEntry[]): { kind: 'own' | 'book'; name: string } | null {
  const same = (a: string) => a.toLowerCase() === to.toLowerCase()
  const o = own.find((x) => same(x.address))
  if (o) return { kind: 'own', name: o.name }
  const e = book.find((x) => same(x.address))
  return e ? { kind: 'book', name: e.name } : null
}

/** Adds `address` to the address book under `name`, from Send's "To" or a transaction's details,
 * unless it looks like an address the book or this browser already knows (bookLookAlikes): then
 * nothing is added and the look-alikes come back, until `anyway`, the hold after their warning, as
 * in Settings. `contract`: tagged as a contract (BookEntry). */
export async function saveToBook(db: IDBDatabase, address: string, name: string, anyway = false, contract = false): Promise<{ entry: BookEntry } | { alike: (Known & LookAlike)[] }> {
  if (!anyway) {
    const alike = await bookLookAlikes(db, address)
    if (alike.length) return { alike }
  }
  return { entry: await putBookEntry(db, address, name, contract) }
}

/** How long the Send screen waits for the relayer's queue to list the Safe's earlier transfers. */
export const HISTORY_WAIT_MS = 8_000

/**
 * The recipients of the Safe's executed transactions that the relayer's queue holds: ETH, tokens,
 * and the calls of a batch. Transactions whose data the queue let go are left out. Throws if the
 * relayer keeps no queue on the chain or doesn't answer in time.
 */
export async function earlierRecipients(db: IDBDatabase, chain: number, safe: Address, upTo: number): Promise<Address[]> {
  if (upTo <= 0) return []
  const q = await queuesFor(db, chain)
  if (!q.relayer) throw new Error('The relayer keeps no queue on this chain.')
  let timer: ReturnType<typeof setTimeout> | undefined
  const late = new Promise<never>((_, no) => {
    timer = setTimeout(() => no(new Error('The relayer’s queue didn’t answer in time.')), HISTORY_WAIT_MS)
  })
  try {
    const txs = await Promise.race([q.relayer.read.inRange(safe, 0, upTo), late])
    const out = new Map<string, Address>()
    for (const t of txs) {
      if (!t.isExecuted || t.isSuccessful === false || t.dataDropped) continue
      try {
        for (const p of payees(decode(fromService(t), safe, true).decoded)) out.set(p.to.toLowerCase(), getAddress(p.to))
      } catch {
        /* a transaction the app can't read: no recipient from it */
      }
    }
    return [...out.values()]
  } finally {
    clearTimeout(timer)
  }
}

// --- the checks ---

/** An address the member's own records know, with how a sentence names it. */
export interface Known {
  address: Address
  /** 'book' and 'own' are the member's own choices; 'sent' is history */
  kind: 'book' | 'own' | 'sent'
  /** in a sentence: "“Bob” in your address book", "your Winterlock Wallet", "an earlier recipient" */
  label: string
}

export interface RecipientCheck {
  to: Address
  /** the recipient as the member's records know it, if they do */
  known?: Known
  /** addresses the member knows that the recipient only looks like */
  lookAlikes: (Known & LookAlike)[]
  /** no transfer to it that this browser knows of, and not in the address book or among the member's Safes */
  firstTime: boolean
  /** it has code: a contract, or an account with an EIP-7702 delegation */
  code: boolean
  /** it has code that isn't an EIP-7702 delegation */
  contract: boolean
  /** a recipient with code: what it was recognised as, if anything */
  wallet?: WalletKind
  /** a recipient with code that isn't recognised as a wallet: what it takes stays there unless it
   * has code to send it on */
  unrecognised: boolean
  /** why the Safe's earlier transfers in the relayer's queue weren't read, if they weren't */
  historyAway?: string
  /** why the recipient's code wasn't read (so `code`, `contract` and `unrecognised` say nothing), if it wasn't */
  codeAway?: string
  /** an unrecognised contract that answers as an ERC-20 token: the member may have meant to send it */
  token?: TokenAt
}

/** Whether the review's warnings (a look-alike, an unrecognised contract, `listed`: a warning list
 * names the recipient or the token) need "hold to send anyway". */
export function needsHold(c: Pick<RecipientCheck, 'lookAlikes' | 'unrecognised'> | null, listed: boolean): boolean {
  return listed || !!c?.lookAlikes.length || !!c?.unrecognised
}

/** Refuses a transfer of a token to the token's own contract: most tokens keep it there for good. */
export function refuseTokenToItself(to: Address, token?: Address): void {
  if (token && to.toLowerCase() === token.toLowerCase())
    throw new Refused('That is the token’s own contract: most tokens keep what is sent there for good, and nobody can get it back. Check the address you meant to send to.')
}

const RANK: Record<Known['kind'], number> = { book: 0, own: 1, sent: 2 }

/** Whose transfer the checks are for: `own`, the person's own accounts as the host knows them, or,
 * without it, those of the member whose signer contract is `owner` (joinedOwn); `history`, the
 * recipients of the account's earlier transfers as the host knows them, read in place of the
 * relayer's queue. */
export interface Whose {
  chain: number
  safe: Address
  owner?: Address
  own?: OwnAccounts
  history?: readonly Address[]
}

/**
 * Everything the member's records know, for a transfer from `safe`: the address book, the member's
 * own accounts and signer contract, the recipients of transfers signed here, and the account's
 * earlier transfers (`history`, else the relayer's queue). One entry per address, the member's own
 * choices first.
 */
export async function knownAddresses(env: Env, ctx: Ctx, p: Whose): Promise<{ known: Known[]; historyAway?: string }> {
  const out = new Map<string, Known>()
  const add = (k: Known) => {
    const had = out.get(k.address.toLowerCase())
    if (!had || RANK[k.kind] < RANK[had.kind]) out.set(k.address.toLowerCase(), k)
  }
  const own = p.own ?? joinedOwn(p.owner ?? null, await joinedSafes(env.db))
  if (own.wallet) add({ address: getAddress(own.wallet), kind: 'own', label: 'your Winterlock Wallet' })
  if (own.signer) add({ address: getAddress(own.signer), kind: 'own', label: 'your Winterlock signer contract' })
  for (const s of own.accounts) add({ address: getAddress(s.address), kind: 'own', label: isOwnWallet(own, s.address) ? 'your Winterlock Wallet' : 'one of your Safes' })
  for (const e of await addressBook(env.db)) add({ address: e.address, kind: 'book', label: e.name ? `“${e.name}” in your address book` : 'an address in your address book' })
  for (const r of await sentTo(env.db)) add({ address: r.address, kind: 'sent', label: 'an earlier recipient' })
  if (p.history) {
    for (const a of p.history) add({ address: getAddress(a), kind: 'sent', label: 'an earlier recipient' })
    return { known: [...out.values()] }
  }
  let historyAway: string | undefined
  try {
    const nonce = await safeState(ctx, p.safe)
      .then((s) => s.nonce)
      .catch(() => 0)
    for (const a of await earlierRecipients(env.db, p.chain, p.safe, nonce)) add({ address: a, kind: 'sent', label: 'an earlier recipient' })
  } catch (e) {
    historyAway = e instanceof Error ? e.message : String(e)
  }
  return { known: [...out.values()], historyAway }
}

/** The checks on a transfer's recipient `to`, from `safe` (`token`: the token sent, if not ETH;
 * `tokens`: the tokens the app knows on the chain, such as the relayer's USDC). */
export async function checkRecipient(env: Env, ctx: Ctx, p: Whose & { to: Address; token?: Address; tokens?: readonly string[] }): Promise<RecipientCheck> {
  refuseTokenToItself(p.to, p.token)
  const to = getAddress(p.to)
  let codeAway: string | undefined
  const [{ known, historyAway }, code] = await Promise.all([
    knownAddresses(env, ctx, p),
    ctx.client.getCode({ address: to }).catch((e: unknown) => {
      codeAway = e instanceof Error ? e.message.split('\n')[0] : String(e)
      return undefined
    }),
  ])
  const exact = known.find((k) => k.address.toLowerCase() === to.toLowerCase())
  // the member's own choices settle it; an address known only from history may itself be a look-alike
  const lookAlikes =
    exact && exact.kind !== 'sent'
      ? []
      : known
          .filter((k) => k.address.toLowerCase() !== to.toLowerCase())
          .flatMap((k) => {
            const m = lookAlike(to, k.address)
            return m ? [{ ...k, ...m }] : []
          })
          .sort((a, b) => RANK[a.kind] - RANK[b.kind])
  // a recipient with code is asked whether it is a wallet: tokens can't be refused, and a contract
  // that takes ETH may have no code to send it on; the member's own Safes and owner contract are
  // known without asking
  const wallet: WalletKind | null = !hasCode(code) ? null : exact?.kind === 'own' ? 'own' : await recogniseWallet(ctx, to, code)
  // a contract that isn't a wallet may be a token's: its address where the recipient's goes
  const token = hasCode(code) && !wallet ? await tokenAt(ctx, to, p.safe, p.tokens) : null
  return {
    to,
    known: exact,
    lookAlikes,
    firstTime: !exact,
    code: hasCode(code),
    contract: hasCode(code) && !isDelegation(code),
    ...(wallet ? { wallet } : {}),
    unrecognised: hasCode(code) && !wallet,
    ...(historyAway ? { historyAway } : {}),
    ...(codeAway ? { codeAway } : {}),
    ...(token ? { token } : {}),
  }
}

// --- a contract on another network (#201) ---
//
// The loss across networks: an address that is a contract on one network, a Safe or an exchange's,
// has no code on the network sent on, and what is sent there stays where nobody can move it unless
// the same contract can be created at that address. Once "To" holds a whole address, Send reads its
// code on the network it sends on and, where there is none, on each other main network the build
// uses, in parallel: one eth_getCode per network, each kept per network and address while the app
// runs. An EIP-7702 delegation is an ordinary account's, as in lib/ens.ts. A read that fails names
// nothing and is made again next time; nothing ever says that an address is clear.

const codes = new Map<string, Promise<Hex>>()

/** The code at `address` on `chain`: one read per network and address while the app runs, a read
 * that fails made again next time. */
function codeAt(db: IDBDatabase, chain: number, address: Address): Promise<Hex> {
  const key = `${chain} ${address.toLowerCase()}`
  let p = codes.get(key)
  if (!p) {
    const read = readCtx(db, chain).then(async (ctx) => (await ctx.client.getCode({ address })) ?? '0x')
    codes.set(key, read)
    read.catch(() => codes.get(key) === read && codes.delete(key))
    p = read
  }
  return p
}

/** The build's other main networks, in its order, where `address` is a contract while it has no
 * code on `chain`, the network sent on. None where it has code on `chain` or that read failed, and
 * none where the build has no other main network: a build of test networks reads nothing. */
export async function contractElsewhere(db: IDBDatabase, chain: number, address: Address): Promise<number[]> {
  const others = buildNetworks().filter((c) => c !== chain && !!chainById(shownAs(c)).mainnet)
  if (!others.length) return []
  const here = await codeAt(db, chain, address).catch(() => null)
  if (here === null || hasCode(here)) return []
  const contract = await Promise.all(others.map((c) => codeAt(db, c, address).then((code) => hasCode(code) && !isDelegation(code), () => false)))
  return others.filter((_, i) => contract[i])
}

/** Forgets the code read (for tests). */
export function forgetCodes() {
  codes.clear()
}

/** An address about to go into the address book, compared with what the book and this browser
 * already know (the book, the member's Safes, earlier recipients): an entry is never compared again
 * (sending to it gives no look-alike warning), so a look-alike is caught here or not at all. */
export async function bookLookAlikes(db: IDBDatabase, address: string): Promise<(Known & LookAlike)[]> {
  const to = getAddress(address)
  const known: Known[] = [
    ...(await addressBook(db)).map((e): Known => ({ address: e.address, kind: 'book', label: e.name ? `“${e.name}” in your address book` : 'an address in your address book' })),
    ...(await joinedSafes(db)).map((s): Known => ({ address: getAddress(s.safe), kind: 'own', label: 'one of your Safes' })),
    ...(await sentTo(db)).map((r): Known => ({ address: r.address, kind: 'sent', label: 'an earlier recipient' })),
  ]
  // one entry per address, the member's own choices first (as knownAddresses keeps them)
  const by = new Map<string, Known>()
  for (const k of known) {
    const had = by.get(k.address.toLowerCase())
    if (!had || RANK[k.kind] < RANK[had.kind]) by.set(k.address.toLowerCase(), k)
  }
  known.splice(0, known.length, ...by.values())
  const same = (k: Known) => k.address.toLowerCase() === to.toLowerCase()
  // the member's own choices settle it; an address known only from history may itself be a look-alike
  if (known.some((k) => same(k) && k.kind !== 'sent')) return []
  return known.filter((k) => !same(k)).flatMap((k) => {
    const m = lookAlike(to, k.address)
    return m ? [{ ...k, ...m }] : []
  })
}
