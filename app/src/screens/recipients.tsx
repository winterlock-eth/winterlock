// The recipient checks in the Send screen (lib/recipients.ts), the address book's place in it and
// in Settings, an ENS name typed into "To" (lib/ens.ts), the warning for a contract on another
// network with no code on the one sent on (#201), and HoldGate: a hold button in place of an action
// while a warning stands.

import { type ComponentChildren, Fragment, type Ref } from 'preact'
import { useEffect, useLayoutEffect, useRef, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { namesOf, shownName } from '../lib/account-networks'
import { short } from '../lib/chain'
import { chainById } from '../lib/chains'
import type { NameSource, TypedName } from '../lib/ens'
import { parseAddress } from '../lib/flows'
import { type TokenAt, TEXTS as WALLET_TEXTS, suggestToken } from '../lib/recipient-wallets'
import { type BookEntry, NAME_MAX, type OwnAccount, type RecipientCheck, TEXTS as CHECK_TEXTS, addressBook, addressGroups, bookLookAlikes, bookName, contractElsewhere, howAlike, putBookEntry, recipientName, removeBookEntry, saveToBook } from '../lib/recipients'
import type { BookClose, BookLook } from '../lib/send-looks'
import { isSoloSafe, soloSafe } from '../lib/solo'
import { accountName, shortAddress } from '../lib/wallet-view'
import { AddrBlocks, AddrPic, ErrorLine, HASH_WORDS, HoldButton, Panel, ShortAddr, icon } from '../ui'
import { useJoinedSafes } from './switcher'

export const TEXTS = {
  /** a first transfer, when no red warning is shown */
  firstTime: 'A first transfer to this address, as far as Winterlock knows.',
  /** a contract that isn't recognised as a wallet: the warning, and the kinds it knows in a fold */
  contract: 'The recipient is a contract that Winterlock doesn’t recognise as a wallet.',
  contractEthTaken: 'It took the ETH in a test run, but if it can’t send ETH on, the ETH stays there forever.',
  contractEth: 'If it takes the ETH but can’t send it on, the ETH stays there forever.',
  contractTokens: 'A contract can’t refuse tokens: if it can’t send them on, they stay there forever.',
  kindsSummary: 'Which wallets Winterlock recognises',
  kinds: 'A Safe, an ERC-4337 account and an EIP-7702 account (an ordinary account with delegated code). This contract answers as none of them. It may still be a wallet of another kind, or a contract made to pass funds on: Winterlock can’t tell.',
  /** above a look-alike's comparison, which shows both addresses in lower case: where the case
   * changes from the address under the field */
  caseNote: 'Shown in lower case: upper and lower case don’t change an address.',
  /** the address-book offer, folded: for an address, and for such a contract under its warning */
  bookSummary: 'Add this address to your address book',
  bookContractSummary: 'Add this contract to your address book',
  bookContract: 'A name in your address book doesn’t make it a wallet: Winterlock still warns that it is a contract.',
  /** data-testid="recipient-pending": next to a first transfer's notice, the pending transactions
   * with an owner's valid signature that pay the same address */
  pendingTo: (nonces: number[], wallet: boolean) => {
    const at = [...new Set(nonces)]
    const where = at.length === 1 ? `nonce ${at[0]}` : `nonces ${at.slice(0, -1).join(', ')} and ${at[at.length - 1]}`
    const owner = wallet ? 'your Winterlock signer' : 'a signer'
    return nonces.length === 1 ? `The transaction pending at ${where}, signed by ${owner}, also pays this address.` : `${nonces.length} transactions pending at ${where}, each signed by ${owner}, also pay this address.`
  },
  /** under the address, on the form and the review: a contract on the networks `on`, with no code
   * on `here`, the network sent on (#201). In the 242.5 px beside the picture at 320 px, two lines
   * where it is a contract on one network ("A contract on Ethereum, but not on Arbitrum One." 209.7
   * and 230.3 px), three on two, never a word alone on the last */
  elsewhere: (on: string, here: string) => `A contract on ${on}, but not on ${here}. Funds sent may be lost.`,
}

/** The networks where `address` is a contract while it has no code on `chain`, the network sent on
 * (lib/recipients.ts, contractElsewhere), read once the address is whole: none while they are read,
 * none for no address. */
export function useContractElsewhere(chain: number, address: Address | null): number[] {
  const app = useApp()
  const [got, setGot] = useState<{ chain: number; address: Address; on: number[] } | null>(null)
  useEffect(() => {
    if (!address) return
    let live = true
    contractElsewhere(app.env.db, chain, address).then((on) => live && setGot({ chain, address, on }))
    return () => {
      live = false
    }
  }, [chain, address])
  return got && got.chain === chain && got.address === address ? got.on : []
}

/** The warning under the address "To" holds and under the same address on the review, in the same
 * words: a contract on the networks `on`, with no code on `chain` (useContractElsewhere); nothing
 * where `on` is empty. */
export function ContractElsewhere(props: { chain: number; on: number[]; testid: string }) {
  if (!props.on.length) return null
  return (
    <p class="error t-small" data-testid={props.testid} data-on={props.on.join(' ')}>
      {TEXTS.elsewhere(namesOf(props.on), shownName(props.chain))}
    </p>
  )
}

/** `children` (an action's button), or while `need`, a hold button that does the same. */
export function HoldGate(props: { need: boolean; label: string; onDone: () => void; testid?: string; children: ComponentChildren }) {
  if (!props.need) return <>{props.children}</>
  return <HoldButton label={props.label} onDone={props.onDone} testid={props.testid} tone="danger" />
}

/** An address in groups of 4 hex digits, the first and last 8 in bold (lib/recipients.ts,
 * addressGroups); a line breaks only between groups. With `other`, it is compared with that address:
 * in lower case, as the check compares them (the checksum's capitals would look like differences),
 * the characters where they differ marked, and the middle isn't dimmed. */
export function GroupedAddress(props: { address: string; other?: string }) {
  const o = props.other ? getAddress(props.other).slice(2).toLowerCase() : null
  return (
    <code class="grouped" data-case={o ? 'lower' : 'checksum'}>
      {addressGroups(props.address).map((g, n) => {
        const chars = [...(o ? g.text.toLowerCase() : g.text)].map((ch, i) => (o && ch !== o[g.at + i] ? <mark key={i}>{ch}</mark> : ch))
        return (
          <Fragment key={g.at}>
            {n > 0 && ' '}
            <span class="group">
              {n === 0 && <span class="dim">0x</span>}
              {g.bold ? <strong>{chars}</strong> : o ? chars : <span class="dim">{chars}</span>}
            </span>
          </Fragment>
        )
      })}
    </code>
  )
}

/** Two addresses one under the other, grouped, in lower case, their differences marked (a spender's
 * look-alike too, screens/approvals.tsx). */
export function Compare(props: { a: string; aLabel: string; b: string; bLabel: string }) {
  return (
    <div class="t-small" data-testid="look-alike-compare">
      {/* where the case changes from the address under the field: said first (#98) */}
      <div class="t-muted" data-testid="case-note">
        {TEXTS.caseNote}
      </div>
      <div>
        {props.aLabel}: <GroupedAddress address={props.a} other={props.b} />
      </div>
      <div>
        {props.bLabel}: <GroupedAddress address={props.b} other={props.a} />
      </div>
    </div>
  )
}

/** What the checks found about a transfer's recipient, on the review before signing; `away`: why
 * they couldn't run; `ethTaken`: an ETH transfer whose Safe's call went through when it was run
 * before the review; `wallet`: from the member's own Safe, "your wallet" in the lines; `listed`: a
 * warning list names the recipient or the token (its warning comes first, above these notes);
 * `pending`: the nonces of pending transactions with an owner's valid signature that pay it too;
 * `name`: the ENS name typed into "To", offered as its name in the address book. */
export function RecipientNotes(props: { check: RecipientCheck | null; away?: string | null; what: 'ETH' | 'tokens'; ethTaken?: boolean; wallet?: boolean; listed?: boolean; pending?: number[]; name?: string }) {
  const app = useApp()
  const c = props.check
  const [name, setName] = useState(bookName(props.name ?? ''))
  const [added, setAdded] = useState<BookEntry | null>(null)
  const [error, setError] = useState<string | null>(null)
  if (!c)
    return props.away ? (
      <p class="error t-small" data-testid="recipient-checks-away">
        The recipient checks couldn’t run: {props.away}. Compare the address yourself.
      </p>
    ) : null

  async function add() {
    try {
      setAdded(await putBookEntry(app.env.db, c!.to, name))
      setError(null)
    } catch (e) {
      setError(short(e))
    }
  }

  // a red warning (a look-alike, a listing, a contract) says enough: no first-time note; a
  // look-alike or a listed address isn't offered for the address book while its warning stands,
  // nor is a token's contract
  const red = c.lookAlikes.length > 0 || !!props.listed || c.unrecognised
  const offerBook = c.lookAlikes.length === 0 && !props.listed && !c.token
  const contractCase = props.what === 'tokens' ? 'tokens' : props.ethTaken ? 'eth-taken' : 'eth'
  const bookOffer = (
    <div class="actions row" data-testid="book-offer">
      <input class="input" data-testid="book-name" autocomplete="off" maxLength={NAME_MAX} value={name} onInput={(e) => setName((e.target as HTMLInputElement).value)} placeholder="Name (optional)" />
      <button type="button" class="btn btn--secondary" data-testid="book-add" onClick={add}>
        Add to address book
      </button>
    </div>
  )

  return (
    <div data-testid="recipient-checks">
      {c.lookAlikes.map((k) => (
        <div key={k.address} class="error t-small" data-testid="look-alike" data-address={k.address} data-lead={k.lead} data-trail={k.trail} data-differ={k.differ}>
          <p>{CHECK_TEXTS.lookAlike(k.label, howAlike(k))}</p>
          <Compare a={c.to} aLabel="Recipient" b={k.address} bLabel="Known" />
        </div>
      ))}
      {c.known && c.known.kind !== 'sent' && (
        <p class="t-small" data-testid="recipient-known" data-kind={c.known.kind}>
          This address is {c.known.label}.
        </p>
      )}
      {c.unrecognised && (
        <div data-testid="recipient-contract" data-what={props.what} data-case={contractCase}>
          <p class="error t-small">
            {TEXTS.contract} {contractCase === 'tokens' ? TEXTS.contractTokens : contractCase === 'eth-taken' ? TEXTS.contractEthTaken : TEXTS.contractEth}
          </p>
          {/* a token's contract (lib/recipient-wallets.ts, tokenAt): the member may have meant to send the token */}
          {c.token && (
            <p class="t-small" data-testid="recipient-token" data-symbol={c.token.symbol ?? ''} data-app-knows={String(c.token.appKnows)} data-held={String(c.token.held > 0n)}>
              {WALLET_TEXTS.tokenContract(c.token)}
              {suggestToken(c.token) && ` ${WALLET_TEXTS.chooseToken(c.token)}`}
            </p>
          )}
          <details class="disclosure t-small" data-testid="recipient-contract-kinds">
            <summary class="disclosure__summary">{TEXTS.kindsSummary}</summary>
            <div class="disclosure__body">
              <p>{TEXTS.kinds}</p>
            </div>
          </details>
        </div>
      )}
      {c.codeAway && (
        <p class="error t-small" data-testid="recipient-code-away">
          Whether the recipient is a contract couldn’t be read: {c.codeAway}.
        </p>
      )}
      {c.historyAway && (
        <p class="error t-small" data-testid="recipient-history-away">
          {props.wallet ? 'Your wallet’s' : 'This Safe’s'} executed transfers in the relayer’s queue weren’t read ({c.historyAway}), so the look-alike check compared fewer addresses.
        </p>
      )}
      {c.firstTime &&
        (added ? (
          <p class="t-small" data-testid="book-added" data-name={added.name}>
            Added to your address book{added.name ? ` as “${added.name}”` : ''}.
          </p>
        ) : (
          <>
            {/* a pending transaction an owner signed pays it already: that note says enough (#93) */}
            {!red && !props.pending?.length && (
              <p class="t-small" data-testid="first-time">
                {TEXTS.firstTime}
              </p>
            )}
            {!!props.pending?.length && (
              <p class="t-small" data-testid="recipient-pending" data-n={props.pending.length} data-nonces={[...new Set(props.pending)].join(' ')}>
                {TEXTS.pendingTo(props.pending, !!props.wallet)}
              </p>
            )}
            {/* folded, so that the button stays within reach (#93); a contract's says what a name
                doesn't do, so the offer doesn't read as vouching for it under its warning */}
            {offerBook && (
              <details class="disclosure" data-testid="book-offer-fold" data-what={c.unrecognised ? 'contract' : 'address'}>
                <summary class="disclosure__summary">{c.unrecognised ? TEXTS.bookContractSummary : TEXTS.bookSummary}</summary>
                <div class="disclosure__body">
                  {c.unrecognised && <p class="t-small">{TEXTS.bookContract}</p>}
                  {bookOffer}
                </div>
              </details>
            )}
            <ErrorLine error={error} />
          </>
        ))}
    </div>
  )
}

/** Under the form's refusal of ETH to a token's contract (lib/recipient-wallets.ts, TokenRefused):
 * a button that switches the form to that token. */
export function TokenInstead(props: { token: TokenAt; onSwitch: () => void }) {
  return (
    <button type="button" class="btn btn--secondary" data-testid="send-token-instead" data-token={props.token.address} data-app-knows={String(props.token.appKnows)} onClick={props.onSwitch}>
      {WALLET_TEXTS.sendInstead(props.token)}
    </button>
  )
}

/** The words of an ENS name typed into Send's "To" (lib/ens.ts, ensAddress), in one place for the
 * wording read. `chain`: the network sent on, by its name. */
export const NAME_TEXTS = {
  placeholder: '0x… or ENS name',
  /** while it is looked up, three dots after the words (LookupDots) */
  reading: (typed: string) => `Looking up ${typed}`,
  /** Review pressed before the lookup answered */
  stillReading: (typed: string) => `Still looking up ${typed}: try again in a moment.`,
  /** under the address: where it came from; for a name kept offchain, the gateway that gave it, in
   * place of which network's address it is, its Ethereum address too, so the line keeps one line
   * beside the picture at 320 px (214 px of 242.5 with "carol.cb.id · " before it; Max, 15 Dec:
   * "make the info a one line"; #267) */
  network: (chain: string) => `ENS: its address for ${chain}.`,
  default: 'ENS: its address for every network.',
  through: (host: string) => `ENS via ${host}`,
  /** on an L2, the Ethereum address, an ordinary account's, the ENS name first: "bob.eth ·
   * Ethereum’s, not Arbitrum One’s", 232 px of 242.5 (#267) */
  ethereum: (name: string, chain: string) => `${name} · Ethereum’s, not ${chain}’s`,
  /** where the person's own records name the address, which stands over it: the ENS name first,
   * which says the address is ENS's, then whose it is, so the line keeps one line beside the
   * picture at 320 px: "bob.eth · its address for Arbitrum One", 215 px of 242.5, where "bob.eth ·
   * ENS: its address for Arbitrum One." took two (248 px); every network's 217 px */
  addressFor: (name: string, chain: string) => `${name} · its address for ${chain}`,
  everyNetwork: 'every network',
  /** the same for a gateway's line: "carol.cb.id · ENS via api.coinbase.com" */
  withName: (name: string, line: string) => `${name} · ${line}`,
  /** the failures, one line each */
  invalid: 'That isn’t an address or an ENS name.',
  noName: (name: string) => `There’s no ENS name ${name}.`,
  noAddress: (name: string, chain: string) => `${name} has no address for ${chain}.`,
  contract: (chain: string) => `This name points to a contract on Ethereum, which may not be the same on ${chain}. Ask for their ${chain} address.`,
  contractHere: (name: string, chain: string) => `${name}’s Ethereum address is a contract on ${chain}, not an ordinary account. Ask for their ${chain} address.`,
  offchain: (name: string) => `${name} is kept offchain, and ENS gateways are switched off in Settings.`,
  gateway: (name: string) => `${name}’s gateway didn’t answer. Try again.`,
  /** a .eth name whose registration has expired, its old records still answering (#260): one line
   * under the field at 320 px, 233 px of the field's 288 at the error's size, where "This name has
   * expired. Ask for a current address." (319 px) took two */
  expired: 'Expired name. Ask for their address.',
  noAnswer: (chain: string) => `${chain}’s node didn’t answer. Try again.`,
}

/** A name typed into "To", the network it is looked up for (lib/ens.ts, nameChainOf) and what the
 * lookup gave: null while it is looked up. */
export interface NamedTo {
  typed: string
  chain: number
  got: TypedName | null
}

/** What the screens show of a name that gave an address: the name over the address (`name`, of
 * `kind`), the ENS name (`ens`) and where the address came from (`line`). */
export interface NameShown {
  name: string
  kind: 'ens' | 'own' | 'book'
  ens: string
  from: NameSource
  line: string
}

/** A name that gave an address, as the screens show it. Names follow Activity's rule (lib/activity.ts,
 * partyName): where the person's own accounts or the address book name the address (`known`,
 * lib/recipients.ts, recipientName), that name stands over it and the ENS name leads the line
 * under it, so their own label is never hidden; else the ENS name stands over it. */
export function nameShown(got: Extract<TypedName, { ok: true }>, chain: number, known?: { kind: 'own' | 'book'; name: string } | null): NameShown {
  const on = chainById(chain).name
  const source = got.via ? NAME_TEXTS.through(got.via) : got.from === 'ethereum' ? NAME_TEXTS.ethereum(got.name, on) : got.from === 'network' ? NAME_TEXTS.network(on) : NAME_TEXTS.default
  // under another name, the ENS name leads; the Ethereum address's line names it already
  const named = got.via ? NAME_TEXTS.withName(got.name, source) : got.from === 'ethereum' ? source : NAME_TEXTS.addressFor(got.name, got.from === 'network' ? on : NAME_TEXTS.everyNetwork)
  const line = known?.name ? named : source
  const over = known?.name ? { name: known.name, kind: known.kind } : { name: got.name, kind: 'ens' as const }
  return { ...over, ens: got.name, from: got.from, line }
}

/** A failed lookup's line. */
export function nameFailure(got: Extract<TypedName, { ok: false }>, typed: string, chain: number): string {
  const on = chainById(chain).name
  const name = got.name ?? typed.trim()
  switch (got.why) {
    case 'invalid':
      return NAME_TEXTS.invalid
    case 'no-name':
      return NAME_TEXTS.noName(name)
    case 'no-address':
      return NAME_TEXTS.noAddress(name, on)
    case 'contract':
      return got.chain === 1 ? NAME_TEXTS.contract(on) : NAME_TEXTS.contractHere(name, on)
    case 'offchain':
      return NAME_TEXTS.offchain(name)
    case 'gateway':
      return NAME_TEXTS.gateway(name)
    case 'expired':
      return NAME_TEXTS.expired
    case 'no-answer':
      return NAME_TEXTS.noAnswer(chainById(got.chain ?? 1).name)
  }
}

/** Three dots after a lookup's words, lit one after another for as long as it runs, still under
 * reduced motion (design/components.css, 50). */
export function LookupDots() {
  return (
    <span class="lookup-dots" data-testid="lookup-dots">
      <span>.</span>
      <span>.</span>
      <span>.</span>
    </span>
  )
}

/** Under "To" while a name typed there is looked up, or where its lookup failed: one line. */
export function NameState(props: { named: NamedTo }) {
  const { typed, chain, got } = props.named
  if (got?.ok) return null
  return (
    <div aria-live="polite">
      {got ? (
        <p class="field__error" data-testid="to-name-state" data-state="failed" data-why={got.why}>
          {nameFailure(got, typed, chain)}
        </p>
      ) : (
        <p class="field__hint" data-testid="to-name-state" data-state="reading">
          {NAME_TEXTS.reading(typed)}
          <LookupDots />
        </p>
      )}
    </div>
  )
}

/** The words of the address book beside Send's "To", in one place for the wording read. */
export const BOOK_TEXTS = {
  /** the button's name and tip */
  button: 'Address book',
  /** the open book's close button: its name and tip, and its words where it is a row at the book's
   * foot */
  close: 'Close the address book',
  closeWords: 'Close',
  own: 'Your accounts',
  book: 'Address book',
  none: 'No addresses yet. Add one after a transfer, or in Settings.',
  /** the pictures' row (look 'pictures'), for a screen reader */
  picks: 'Your accounts and address book',
  /** the hint under "To" for an address neither the book nor the person's accounts know, and its
   * naming step (ToRecipient) */
  hint: 'Add to address book',
  name: 'Name in your address book',
  namePlaceholder: 'Name',
  save: 'Save',
  /** the naming step's close button, its name and tip: the address isn't added */
  cancel: 'Don’t add to address book',
  saveAnyway: 'Hold to save it anyway',
  added: (name: string) => `Added to your address book as “${name}”.`,
}

/** What the person's own records know on Send's form, for `chain`, sending from `from`: the book's
 * rows (`here`, their accounts on the chain but `from` and those hidden from the switcher's list,
 * their Winterlock Wallet named before it is in the list, as the switcher names it; `entries`, the
 * address book's other entries, by name), and `own`, every account of theirs, for the name over an
 * address (lib/recipients.ts, recipientName). Null while it is read; `put` adds a book entry read. */
function useKnown(chain: number, from: Address) {
  const app = useApp()
  const joined = useJoinedSafes()
  const [book, setBook] = useState<BookEntry[] | null>(null)
  useEffect(() => {
    addressBook(app.env.db).then(setBook, () => setBook([]))
  }, [])
  if (joined === null || book === null) return null
  const owner = app.adminDevice ? getAddress(app.adminDevice.owner) : null
  const same = (a: string, b: string) => a.toLowerCase() === b.toLowerCase()
  const name = (s: { safe: string; name?: string }) => accountName(!!owner && isSoloSafe(getAddress(s.safe), owner), s.name)
  const listed = joined.filter((s) => s.chain === chain && !s.hidden && !same(s.safe, from))
  const wallet = owner && !app.earlierOwner && !joined.some((s) => s.chain === chain && isSoloSafe(s.safe, owner)) && !isSoloSafe(from, owner) ? soloSafe(owner) : null
  const here: OwnAccount[] = [...(wallet ? [{ address: wallet, name: accountName(true) }] : []), ...listed.map((s) => ({ address: getAddress(s.safe), name: name(s) }))]
  const entries = book.filter((e) => !here.some((o) => same(o.address, e.address)) && !same(e.address, from))
  // every account of theirs, this chain's names first
  const own: OwnAccount[] = [
    ...joined.filter((s) => s.chain === chain).map((s) => ({ address: getAddress(s.safe), name: name(s) })),
    ...(owner && !app.earlierOwner ? [{ address: soloSafe(owner), name: accountName(true) }] : []),
    ...joined.filter((s) => s.chain !== chain).map((s) => ({ address: getAddress(s.safe), name: name(s) })),
  ]
  const put = (e: BookEntry) => setBook([...book.filter((x) => !same(x.address, e.address)), e])
  return { here, entries, own, book, owner, put }
}

/** The button beside Send's "To" that opens the address book on the screen (RecipientBook,
 * `controls` its id): the book's icon, named for a screen reader and in its tip. With `cross`
 * (send-looks.ts, 'toggle'), while the book is open it shows the cross in the book's place and its
 * tip says it closes it. */
export function BookButton(props: { open: boolean; controls: string; onToggle: () => void; disabled?: boolean; cross?: boolean; buttonRef?: Ref<HTMLButtonElement> }) {
  const x = !!props.cross && props.open
  return (
    <button ref={props.buttonRef} type="button" class="menu-button" aria-expanded={props.open} aria-controls={props.controls} aria-label={BOOK_TEXTS.button} title={x ? BOOK_TEXTS.close : BOOK_TEXTS.button} data-testid="book-button" data-cross={x ? '' : undefined} disabled={props.disabled} onClick={props.onToggle}>
      <svg class="menu-button__icon" aria-hidden="true" focusable="false">
        <use href={icon(x ? 'nav-close' : 'addr-book')} />
      </svg>
    </button>
  )
}

/** The address book's look C, the fold (send-looks.ts, 'fold'): "Address book" under "To", the
 * disclosure's link on a button (design/components.css, 18), opening the book in place under it. */
export function BookFold(props: { open: boolean; controls: string; onToggle: () => void; disabled?: boolean }) {
  return (
    <button type="button" class="disclosure__button recipient-fold" aria-expanded={props.open} aria-controls={props.controls} data-testid="book-button" disabled={props.disabled} onClick={props.onToggle}>
      <span class="disclosure__link">{BOOK_TEXTS.button}</span>
    </button>
  )
}

/** The address book beside Send's "To" (design/components.css, 50): the person's own accounts on
 * `chain` first, their Winterlock Wallet and the Safes they joined there, but `from`, the one
 * sending, and those hidden from the switcher's list; then the address book's entries, by name.
 * Each a row with its picture, its name and its short address; a tap fills "To" (`onPick`). `look`
 * (send-looks.ts): 'box', inside the field's edge, and 'layer', grained as the account menu, open
 * upward over what stands above the field's row (Max, 15 Dec: "open the address book to the top not
 * to the bottom, where I have to scroll"), as tall as the room between the row and the screen's bar
 * allows, and close (`onClose`) by Escape, a tap outside the field (the element with
 * data-book-root) or their close button, `close`: 'corner', a cross at the top right, on the first
 * group's label's line; 'foot', a row at the book's foot, by the field; 'toggle', none in the book,
 * as the book's own button turns to a cross (BookButton). 'fold', in place under its fold, no edge. */
export function RecipientBook(props: { id: string; chain: number; from: Address; onPick: (a: Address) => void; look?: BookLook; close?: BookClose; onClose?: () => void }) {
  const known = useKnown(props.chain, props.from)
  const look = props.look ?? 'box'
  const up = look === 'box' || look === 'layer'
  const close = props.close ?? 'corner'
  const ref = useRef<HTMLDivElement>(null)
  useEffect(() => {
    if (!up) return
    const key = (e: KeyboardEvent) => {
      if (e.key === 'Escape') props.onClose?.()
    }
    const outside = (e: PointerEvent) => {
      if (!(e.target instanceof Element) || !e.target.closest('[data-book-root]')) props.onClose?.()
    }
    addEventListener('keydown', key)
    addEventListener('pointerdown', outside)
    return () => {
      removeEventListener('keydown', key)
      removeEventListener('pointerdown', outside)
    }
  }, [up])
  // open upward: no taller than the room over the field's row, under the screen's sticky bar, and
  // in view, the page scrolled where it stood further down (its scroll margin clears the bar)
  useLayoutEffect(() => {
    const el = ref.current
    if (!up || !known || !el) return
    const screen = el.closest('.screen')
    const bar = screen?.querySelector('.screen-bar--sticky')
    if (screen && bar) {
      const room = el.getBoundingClientRect().bottom - screen.getBoundingClientRect().top - bar.getBoundingClientRect().height
      if (room > 0) el.style.maxHeight = `${room}px`
    }
    el.scrollIntoView?.({ block: 'nearest' })
  }, [up, !!known])
  if (!known) return null
  const { here, entries, owner } = known
  const row = (a: Address, name: string, kind: 'own' | 'book') => (
    <li key={a}>
      <button type="button" class="list-row list-row--link" data-testid="book-pick" data-address={a} data-kind={kind} onClick={() => props.onPick(a)}>
        <AddrPic address={a} hash={!!owner && isSoloSafe(a, owner)} />
        <span class="list-row__main">
          <span class="list-row__title">{name}</span>
          <span class="list-row__meta">
            <ShortAddr value={a} />
          </span>
        </span>
      </button>
    </li>
  )
  const groups = [
    ...(here.length ? [{ label: BOOK_TEXTS.own, body: <ul class="list">{here.map((o) => row(o.address, o.name, 'own'))}</ul> }] : []),
    { label: BOOK_TEXTS.book, body: entries.length ? <ul class="list">{entries.map((e) => row(e.address, e.name || shortAddress(e.address), 'book'))}</ul> : <p class="recipient-book__none">{BOOK_TEXTS.none}</p> },
  ]
  return (
    <div ref={ref} class={`recipient-book${look === 'box' ? '' : ` recipient-book--${look}`}`} id={props.id} data-testid="recipient-book" data-look={look} data-close={up ? close : undefined}>
      {groups.map((g, i) => (
        <Fragment key={g.label}>
          {i === 0 && up && close === 'corner' ? (
            <div class="recipient-book__head">
              <p class="recipient-book__label">{g.label}</p>
              <button type="button" class="menu-button recipient-book__close" aria-label={BOOK_TEXTS.close} title={BOOK_TEXTS.close} data-testid="book-close" onClick={props.onClose}>
                <svg class="menu-button__icon" aria-hidden="true" focusable="false">
                  <use href={icon('nav-close')} />
                </svg>
              </button>
            </div>
          ) : (
            <p class="recipient-book__label">{g.label}</p>
          )}
          {g.body}
        </Fragment>
      ))}
      {up && close === 'foot' && (
        <button type="button" class="recipient-book__foot" data-testid="book-close" onClick={props.onClose}>
          <svg class="recipient-book__foot-icon" aria-hidden="true" focusable="false">
            <use href={icon('nav-close')} />
          </svg>
          <span>{BOOK_TEXTS.closeWords}</span>
        </button>
      )}
    </div>
  )
}

/** The address book's look B, the pictures (send-looks.ts, 'pictures'): no button; under "To",
 * while it holds no address, a row of the same accounts and names as RecipientBook's, each its
 * picture over its name, cut with "…", the row scrolling sideways past the panel's width; a tap
 * fills "To" (`onPick`). Nothing where there are none. */
export function BookPicks(props: { chain: number; from: Address; onPick: (a: Address) => void; disabled?: boolean }) {
  const known = useKnown(props.chain, props.from)
  if (!known) return null
  const { here, entries, owner } = known
  const rows = [...here.map((o) => ({ ...o, kind: 'own' as const })), ...entries.map((e) => ({ address: e.address, name: e.name || shortAddress(e.address), kind: 'book' as const }))]
  if (!rows.length) return null
  return (
    <div class="recipient-picks" role="group" aria-label={BOOK_TEXTS.picks} data-testid="recipient-book" data-look="pictures">
      {rows.map((r) => (
        <button key={r.address} type="button" class="recipient-pick" data-testid="book-pick" data-address={r.address} data-kind={r.kind} title={r.address} disabled={props.disabled} onClick={() => props.onPick(r.address)}>
          <AddrPic address={r.address} hash={!!owner && isSoloSafe(r.address, owner)} />
          <span class="recipient-pick__name">{r.name}</span>
          <span class="sr-only">, {shortAddress(r.address)}</span>
        </button>
      ))}
    </div>
  )
}

/** The naming step of "Add to address book" (ToRecipient; design/components.css, 50): the name field
 * (`fieldRef`) with `name`, Save beside it unless a look-alike stands (`alike`), and a close button
 * at the row's end (Max, 15 Dec: "a close option when adding a user and typing the name. so I
 * cancel the creation of a new address entry"). Enter saves (`onSave`), never submitting Send's
 * form; the close button and Escape cancel (`onCancel`). */
export function BookNaming(props: { name: string; onName: (name: string) => void; onSave: () => void; onCancel: () => void; alike: boolean; disabled?: boolean; fieldRef?: Ref<HTMLInputElement> }) {
  return (
    <div class="to-recipient__naming">
      <input
        ref={props.fieldRef}
        class="input"
        data-testid="to-book-name"
        aria-label={BOOK_TEXTS.name}
        autocomplete="off"
        maxLength={NAME_MAX}
        placeholder={BOOK_TEXTS.namePlaceholder}
        value={props.name}
        disabled={props.disabled}
        onInput={(e) => props.onName((e.target as HTMLInputElement).value)}
        onKeyDown={(e) => {
          // inside Send's form: Enter saves the name, never submits the form
          if (e.key === 'Enter') {
            e.preventDefault()
            if (!props.alike) props.onSave()
          } else if (e.key === 'Escape') {
            e.preventDefault()
            props.onCancel()
          }
        }}
      />
      {!props.alike && (
        <button type="button" class="btn btn--secondary" data-testid="to-book-save" disabled={props.disabled || !bookName(props.name)} onClick={props.onSave}>
          {BOOK_TEXTS.save}
        </button>
      )}
      <button type="button" class="menu-button" data-testid="to-book-cancel" aria-label={BOOK_TEXTS.cancel} title={BOOK_TEXTS.cancel} disabled={props.disabled} onClick={props.onCancel}>
        <svg class="menu-button__icon" aria-hidden="true" focusable="false">
          <use href={icon('nav-close')} />
        </svg>
      </button>
    </div>
  )
}

/** The address "To" holds, under the field (design/components.css, 50): its picture beside it in
 * blocks, as RecipientAddress, and over it the name the person's own records give it, one of their
 * accounts' or the address book's (lib/recipients.ts, recipientName). Where neither knows it, a
 * small hint under it, "Add to address book", opens in place a name field over the address, where
 * the name will stand, and Save beside it: saved (lib/recipients.ts, saveToBook), the name stands
 * over the address. An address that looks like one already known is saved only after its warning
 * and a hold, as in Settings. Enter in the name field saves; its close button and Escape drop the
 * name and leave the step, the hint back under the address with focus on it (BookNaming). `hash`: the person's
 * own Winterlock Wallet, whose picture takes the badge. `ens`: the ENS name typed into "To" that gave
 * the address (nameShown): its name stands over the address, where it came from under it, and the
 * ENS name is offered when the hint is tapped. `onKnown`: told the name the person's records give
 * the address, for nameShown. `elsewhere`: the networks where it is a contract while it has no code
 * on `chain` (useContractElsewhere), warned of under it. */
export function ToRecipient(props: { address: Address; chain: number; from: Address; testid?: string; hash?: boolean; disabled?: boolean; ens?: NameShown; elsewhere?: number[]; onKnown?: (k: { address: Address; kind: 'own' | 'book'; name: string } | null) => void }) {
  const app = useApp()
  const known = useKnown(props.chain, props.from)
  const [naming, setNaming] = useState(false)
  const [name, setName] = useState('')
  const [alike, setAlike] = useState<Awaited<ReturnType<typeof bookLookAlikes>> | null>(null)
  const [error, setError] = useState<string | null>(null)
  const [said, setSaid] = useState('')
  const field = useRef<HTMLInputElement>(null)
  // the hint, which takes focus back where the naming step is cancelled
  const hint = useRef<HTMLButtonElement>(null)
  const cancelled = useRef(false)
  // another address in "To": its own step, none open
  useEffect(() => {
    setNaming(false)
    setName('')
    setAlike(null)
    setError(null)
  }, [props.address])
  useEffect(() => {
    if (naming) field.current?.focus()
    else if (cancelled.current) hint.current?.focus()
    cancelled.current = false
  }, [naming])
  const a = getAddress(props.address)
  const shown = known ? recipientName(a, known.own, known.book) : undefined
  useEffect(() => {
    if (shown !== undefined) props.onKnown?.(shown && { address: a, ...shown })
  }, [a, shown?.kind, shown?.name])

  async function save(anyway: boolean) {
    if (!bookName(name)) return
    try {
      const got = await saveToBook(app.env.db, a, name, anyway)
      if ('alike' in got) return setAlike(got.alike)
      known?.put(got.entry)
      setNaming(false)
      setAlike(null)
      setError(null)
      setSaid(BOOK_TEXTS.added(got.entry.name))
    } catch (e) {
      setError(short(e))
    }
  }

  /** The naming step left with nothing added: the name typed, a look-alike's warning and an error go. */
  function cancel() {
    cancelled.current = true
    setNaming(false)
    setName('')
    setAlike(null)
    setError(null)
  }

  return (
    <div class="to-recipient" data-testid="to-recipient" data-known={shown === undefined ? 'reading' : shown ? shown.kind : 'none'}>
      <div class="addr-pic-row">
        <AddrPic address={a} size={32} hash={props.hash} />
        <div class="to-recipient__main">
          {naming ? (
            <BookNaming
              name={name}
              onName={(n) => {
                setName(n)
                setAlike(null)
              }}
              onSave={() => void save(false)}
              onCancel={cancel}
              alike={!!alike}
              disabled={props.disabled}
              fieldRef={field}
            />
          ) : props.ens ? (
            <p class="to-recipient__name" data-testid="to-name" data-kind={props.ens.kind}>
              {props.ens.name}
            </p>
          ) : (
            shown?.name && (
              <p class="to-recipient__name" data-testid="to-name" data-kind={shown.kind}>
                {shown.name}
              </p>
            )
          )}
          <AddrBlocks value={a} testid={props.testid} />
          {props.hash && <span class="sr-only">{HASH_WORDS}</span>}
          {props.ens && (
            <p class="field__hint" data-testid="to-name-source" data-from={props.ens.from}>
              {props.ens.line}
            </p>
          )}
          <ContractElsewhere chain={props.chain} on={props.elsewhere ?? []} testid="to-elsewhere" />
          {shown === null && !naming && (
            <button
              ref={hint}
              type="button"
              class="to-hint"
              data-testid="to-book-hint"
              disabled={props.disabled}
              onClick={() => {
                // a typed ENS name is the name offered
                setName(bookName(props.ens?.ens ?? ''))
                setNaming(true)
              }}
            >
              <svg class="to-hint__icon" aria-hidden="true" focusable="false">
                <use href={icon('addr-book')} />
              </svg>
              <span class="to-hint__words">{BOOK_TEXTS.hint}</span>
            </button>
          )}
        </div>
      </div>
      {/* the warning above the hold that answers it, as in Settings */}
      {naming &&
        alike?.map((k) => (
          <div key={k.address} class="error t-small" data-testid="to-book-alike" data-address={k.address}>
            <p>{CHECK_TEXTS.bookLookAlike(k.label, howAlike(k))}</p>
            <Compare a={a} aLabel="New" b={k.address} bLabel="Known" />
          </div>
        ))}
      {naming && alike && <HoldButton label={BOOK_TEXTS.saveAnyway} tone="danger" testid="to-book-save-anyway" disabled={props.disabled} onDone={() => save(true)} />}
      <ErrorLine error={error} />
      <span class="sr-only" aria-live="polite">
        {said}
      </span>
    </div>
  )
}

/** The address book in Settings: its entries, one to add, one to remove. */
export function AddressBookSetting() {
  const app = useApp()
  const [book, setBook] = useState<BookEntry[] | null>(null)
  const [k, setK] = useState(0)
  const [address, setAddress] = useState('')
  const [name, setName] = useState('')
  const [error, setError] = useState<string | null>(null)
  // look-alikes of the address being added, shown until the member holds to add it anyway
  const [alike, setAlike] = useState<{ to: string; found: Awaited<ReturnType<typeof bookLookAlikes>> } | null>(null)
  useEffect(() => {
    addressBook(app.env.db).then(setBook)
  }, [k])

  async function put(anyway: boolean) {
    try {
      const a = parseAddress(address)
      if (!anyway) {
        const found = await bookLookAlikes(app.env.db, a)
        if (found.length) return setAlike({ to: a, found })
      }
      await putBookEntry(app.env.db, a, name)
      setAddress('')
      setName('')
      setAlike(null)
      setError(null)
      setK(k + 1)
    } catch (err) {
      setError(short(err))
    }
  }

  async function add(e: Event) {
    e.preventDefault()
    await put(false)
  }

  return (
    <Panel title="Address book" testid="address-book">
      {book?.length === 0 && <p class="t-muted t-small">None yet.</p>}
      {book?.map((e) => (
        <div key={e.address} class="t-small book-entry" data-testid="book-entry" data-address={e.address}>
          <AddrPic address={e.address} />
          <p>
            {e.name && (
              <>
                <strong>{e.name}</strong>
                <br />
              </>
            )}
            <code>{e.address}</code>
          </p>
          <button
            type="button"
            class="btn btn--secondary"
            data-testid="book-remove"
            onClick={async () => {
              await removeBookEntry(app.env.db, e.address)
              setK(k + 1)
            }}
          >
            Remove
          </button>
        </div>
      ))}
      <form class="actions" onSubmit={add}>
        <input class="input"
          data-testid="book-address-input"
          autocomplete="off"
          spellcheck={false}
          value={address}
          onInput={(e) => {
            setAddress((e.target as HTMLInputElement).value)
            setAlike(null)
          }}
          placeholder="0x…"
        />
        <input class="input" data-testid="book-name-input" autocomplete="off" maxLength={NAME_MAX} value={name} onInput={(e) => setName((e.target as HTMLInputElement).value)} placeholder="Name (optional)" />
        {/* the warning above the hold that answers it */}
        {alike?.found.map((k) => (
          <div key={k.address} class="error t-small" data-testid="book-look-alike" data-address={k.address} data-lead={k.lead} data-trail={k.trail} data-differ={k.differ}>
            <p>{CHECK_TEXTS.bookLookAlike(k.label, howAlike(k))}</p>
            <Compare a={alike.to} aLabel="New" b={k.address} bLabel="Known" />
          </div>
        ))}
        {alike ? (
          <HoldButton label="Hold to add it anyway" tone="danger" testid="book-save-anyway" onDone={() => put(true)} />
        ) : (
          <button type="submit" class="btn btn--secondary" data-testid="book-save">
            Add to address book
          </button>
        )}
      </form>
      <ErrorLine error={error} />
      {/* what it is for, folded under the group's rows and its form */}
      <details class="disclosure" data-testid="address-book-what">
        <summary class="disclosure__summary">What your address book does</summary>
        <div class="disclosure__body">
          <p class="t-small">Addresses you send to, with names you give them. Send lists them beside “To”, and warns when a recipient only looks like one of them. They stay in this browser.</p>
        </div>
      </details>
    </Panel>
  )
}
