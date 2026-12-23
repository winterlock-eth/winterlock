// The Safe switcher at the top of every screen, once the browser has an owner: it names the chosen
// Safe (lib/current.ts) on two lines, its name (a team Safe's after "Safe: "), then its networks'
// logos and its short address: on its home and the screens that don't act, every network it is on
// (lib/account-networks.ts), stacked; on a screen that acts, the one network it acts on
// (lib/account-menu.ts, actsOn; #195). It opens a menu of the member's wallet and Safes
// (lib/account-menu.ts), a row an address with its networks' logos, each always in its place: the
// wallet; the first Safes, the others under "Show all"; the one open now filled, a bar at its edge;
// a Safe the member only watches with the crossed-out key after its name (screens/ask-team.tsx), as
// its signers were last read; each row's address with its icon a button of its own that copies
// it (RowCopy), the rest of the row opening the account; each Safe with its own menu (rename it, its
// exposure check, see it on the explorer, hide it from the list, on each network the member has it on). Settings, the
// lock and feedback are the screen bar's menu (ui.tsx). The
// member's own Winterlock Wallet is named before it is in the list, by its address, which is known
// before the relayer creates it with its first transaction (#99): choosing it puts it in the list and
// opens its screen, as the home's "Make my Winterlock Wallet" does. Not while a site's request is
// open (#/dapp): it decides for one Safe. Nor during a read-only Safe check. The toggle's second
// line, the networks' logos and the short address with the copy icon, is a button of its own laid
// over it (AddressCopy), so a tap there copies the address and never opens the menu. Nor on a
// token's page: a detail of the account its home has chosen
// (lib/account-menu.ts, switcherShown). Where something waits for the signer's signature in an
// account, as the background counted it for the toolbar icon (lib/waiting-badge.ts), or in the flat
// wallet as the wallet counts it (WaitsForYouContext), the count badge says so
// (design/components.css, 51): on the toggle for the other accounts, in the menu on each one's row
// and after "Show all". The menu ends with "Add a Safe" (screens/join.tsx).

import { type ComponentChildren, createContext } from 'preact'
import { useContext, useEffect, useId, useRef, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { type JoinedSafe, addOwnSafe, joinedSafes, watchSafes } from '../lib/safe-list'
import { COPY_TEXTS, type Lines, type MenuRow, TEXTS, accountLines, actsOn, barName, explorerUrl, hideSafe, menuParts, renameSafe, safeActions, switcherShown, waitsAmong, waitsIn } from '../lib/account-menu'
import { type SafeOn, accountNetworks, keptSafeNetworks, watchSafeNetworks } from '../lib/account-networks'
import { cameFrom } from '../lib/came-from'
import { ctxFor, short } from '../lib/chain'
import { enabledChains } from '../lib/chains'
import { type Chosen, currentSafe, watchChosen } from '../lib/current'
import { type OwnAccounts, joinedOwn } from '../lib/recipients'
import { isMade, isSoloSafe, soloSafe } from '../lib/solo'
import { shortAddress } from '../lib/wallet-view'
import { waitingForYou } from '../lib/waiting-badge'
import { AddrFull, AddrPic, Chevron, CopyIcon, CopyIconButton, InBar, Mark, Menu, type MenuAction, NetworkMarks, ShortAddr, coverUnder, go, icon, useCopy } from '../ui'
import { SignKey } from './ask-team'
import { NameField, hasName, useMissing } from './name-field'

/** The member's own wallets seen created, by chain and address: created stays created, so they
 * aren't read again. */
const seenMade = new Set<string>()
const madeKey = (s: { chain: number; safe: string }) => `${s.chain}:${s.safe.toLowerCase()}`
/** While the switcher names a wallet not created yet, how often it looks again (the relayer
 * creates it with its first transaction). */
const MADE_POLL_MS = 20_000
/** How often the switcher reads again what the background counted, while the page is in view: the
 * background asks the queues every 5 minutes (lib/waiting-badge.ts, WAITING_EVERY). */
const WAITS_POLL_MS = 60_000

/** What the switcher read last in each database, for whose signer: the member's accounts, the one
 * chosen, and the networks each team Safe was read standing on. Each screen has a switcher of its
 * own (ui.tsx, Screen), made anew on each move between screens: it shows these at once while it
 * reads them again, so the bar keeps the account's name and picture from one screen to the next,
 * where it showed the # mark alone, then "No wallet or Safe yet", for a frame each (#295). */
const lastRead = new WeakMap<IDBDatabase, { owner: Address | null; list: JoinedSafe[]; chosen: Chosen | null; stands: ReadonlyMap<string, SafeOn[]> }>()
/** What the background counted, as each database's last read gave it (useWaitsForYou): the count
 * badge stays on the bar from one screen to the next. */
const lastWaits = new WeakMap<IDBDatabase, ReadonlyMap<string, number>>()

/** The count badge: `n` transactions wait for the signer's signature (design/components.css, 51),
 * the number, its words for a screen reader and in its title; `more`, after the words, says where
 * (the toggle's "in your other accounts"). */
export function WaitMark(props: { n: number; more?: string }) {
  const words = TEXTS.toSign(props.n)
  const more = props.more ?? ''
  return (
    <>
      <span class="count-badge" aria-hidden="true" title={words + more} data-testid="wait-mark" data-n={props.n}>
        {props.n > 99 ? '99+' : String(props.n)}
      </span>
      <span class="sr-only">
        , {words}
        {more}
      </span>
    </>
  )
}

/** Where the count badge's counts come from, by waitingKey: the extension's background
 * (lib/waiting-badge.ts, waitingForYou), or the flat wallet's own count of its team Safes
 * (screens/wallet-team.tsx, walletWaits). */
export const WaitsForYouContext = createContext<(db: IDBDatabase) => Promise<ReadonlyMap<string, number>>>(waitingForYou)

/** Reads what waits for the signer in each account (as useWaitsForYou does) into the page's last
 * count, so a screen's first frame has it: Home's first open waits for it (router.tsx, Home). */
export async function readWaitsNow(db: IDBDatabase, read: (db: IDBDatabase) => Promise<ReadonlyMap<string, number>>): Promise<void> {
  lastWaits.set(db, await read(db))
}

/** What waits for the signer's signature in each account, as the background last counted it
 * (lib/waiting-badge.ts, waitingForYou) or the wallet counts it (WaitsForYouContext), read again
 * when `again` changes and every WAITS_POLL_MS while the page is in view. */
export function useWaitsForYou(again: unknown): ReadonlyMap<string, number> {
  const app = useApp()
  const read = useContext(WaitsForYouContext)
  const [counts, setCounts] = useState<ReadonlyMap<string, number>>(() => lastWaits.get(app.env.db) ?? new Map())
  const [tick, setTick] = useState(0)
  useEffect(() => {
    const t = setInterval(() => {
      if (document.visibilityState === 'visible') setTick((n) => n + 1)
    }, WAITS_POLL_MS)
    return () => clearInterval(t)
  }, [])
  useEffect(() => {
    let live = true
    read(app.env.db).then(
      (c) => {
        lastWaits.set(app.env.db, c)
        if (live) setCounts(c)
      },
      () => {},
    )
    return () => {
      live = false
    }
  }, [again, tick])
  return counts
}

/** A row's class: the account open now filled, a bar at its edge (design/components.css, 27). */
const rowClass = (base: string, open: boolean) => (open ? `${base} switcher__current` : base)

/** Whether the member only watches a team Safe: `owner` is none of its signers on any network it was
 * read on (`on`, lib/account-networks.ts). Not said while it was read on none. */
export const watchesOnly = (on: readonly SafeOn[], owner: Address) => on.length > 0 && !on.some((s) => s.owners.some((o) => isAddressEqual(o, owner)))

/** An account's two lines: its name, with `tags` beside it and, where `chevron` (the toggle), the
 * chevron right after it and `after` after the chevron; then its networks' logos, Ethereum first
 * and on top as in the bar (NetworkMarks' `firstOnTop`; Max, Q301), and its short address, the
 * networks said for a screen reader in the build's order. `title`: the name's class. `copy` (the toggle):
 * the second line is the address's copy, a button of its own (CopyAddress), so here the networks
 * and the short address are said for a screen reader only, and the toggle reads as before. `rowCopy`
 * (the menu's rows): the address's copy lies over the second line, after the networks' logos
 * (RowCopy), so here the address is said for a screen reader only. */
export function Who(props: { lines: Lines; address: Address; title: string; chevron?: boolean; tags?: ComponentChildren; after?: ComponentChildren; copy?: boolean; rowCopy?: boolean }) {
  return (
    <>
      <span class="switcher__line">
        <span class={props.title}>{props.lines.name}</span>
        {props.tags}
        {props.chevron && <Chevron class="switcher__chevron" />}
        {props.after}
      </span>
      {props.copy ? (
        <span class="sr-only">
          {props.lines.said}
          <ShortAddr value={props.address} />
        </span>
      ) : (
        <span class="switcher__meta">
          <NetworkMarks chains={props.lines.chains} firstOnTop />
          <span class="sr-only">{props.lines.said}</span>
          <span class={props.rowCopy ? 'sr-only' : undefined}>
            <ShortAddr value={props.address} />
          </span>
        </span>
      )}
    </>
  )
}

/** The toggle's second line as its copy (design/components.css, 27): one button named "Copy
 * address" over the networks' logos on `chains`, the short address and the copy icon, so a tap
 * anywhere on them copies the whole address and one highlight covers them; `done`, the check in
 * the icon's place and "Copied" said in a polite live region. The logos stack in the bar's order,
 * Ethereum first and on top, then Base, then Arbitrum One (NetworkMarks' `firstOnTop`; Max, 18 Dec). */
export function CopyAddress(props: { address: Address; chains: number[]; done: boolean; copy: () => void }) {
  return (
    <CopyIcon text={props.address} done={props.done} copy={props.copy} class="switcher__meta switcher__copy" iconClass="switcher__copy-icon" testid="switcher-copy">
      <NetworkMarks chains={props.chains} firstOnTop />
      <span data-testid="switcher-address">
        <ShortAddr value={props.address} />
      </span>
    </CopyIcon>
  )
}

/** CopyAddress copying `address` whole, its done state for 1.6 s (ui.tsx, useCopy). */
function AddressCopy(props: { address: Address; chains: number[] }) {
  const [done, copy] = useCopy(props.address)
  return <CopyAddress address={props.address} chains={props.chains} done={done} copy={copy} />
}

/** A menu row's copy (design/components.css, 27; Max, 22 Dec): the short address and the copy icon, one
 * button only as wide as they are and one line tall, laid over the row's second line after the
 * networks' logos (`marks` of them), never inside the row's link: a tap on it copies the whole
 * address and leaves the menu open, and a tap anywhere else on the row opens the account. */
export function RowCopy(props: { address: Address; marks: number }) {
  return (
    <span class="switcher__row-copy" style={{ '--marks': props.marks }}>
      <CopyIconButton text={props.address} ariaLabel={`${COPY_TEXTS.copy}: ${shortAddress(props.address)}`} class="switcher__meta switcher__copy" iconClass="switcher__copy-icon" testid="safe-row-copy">
        <ShortAddr value={props.address} />
      </CopyIconButton>
    </span>
  )
}

const safesRetry = new Set<(db: IDBDatabase) => void>()

/** The member's list of Safes, kept current: a rename shows at once on the screens already open
 * (#145). Until it is read, the switcher's last read (lastRead), so a screen made anew shows at
 * once; null while unread or after a read failure (never coerced to an empty list), with `error`
 * set and `retry` to read again. */
export function useJoinedSafesState(): { list: JoinedSafe[] | null; error: string | null; retry: () => void } {
  const app = useApp()
  const [list, setList] = useState<JoinedSafe[] | null>(() => lastRead.get(app.env.db)?.list ?? null)
  const [error, setError] = useState<string | null>(null)
  const [attempt, setAttempt] = useState(0)
  useEffect(() => {
    let live = true
    const read = () =>
      joinedSafes(app.env.db).then(
        (l) => {
          if (!live) return
          setList(l)
          setError(null)
        },
        (e: unknown) => {
          if (!live) return
          setError(short(e))
        },
      )
    const again = (db: IDBDatabase) => {
      if (!live || db !== app.env.db) return
      setError(null)
      setAttempt((n) => n + 1)
    }
    void read()
    const stop = watchSafes(read)
    safesRetry.add(again)
    return () => {
      live = false
      stop()
      safesRetry.delete(again)
    }
  }, [app.env.db, attempt])
  const retry = () => {
    for (const again of [...safesRetry]) again(app.env.db)
  }
  return { list, error, retry }
}

/** The member's list of Safes, kept current (useJoinedSafesState): null while unread or if reading
 * fails. */
export function useJoinedSafes(): JoinedSafe[] | null {
  return useJoinedSafesState().list
}

/** The member's own accounts in the catalog, kept current (useJoinedSafesState; lib/recipients.ts,
 * joinedOwn): what Send's address book and the name over "To" know there (screens/recipients.tsx,
 * OwnAccountsContext). `own` is null until the list is read or when reading fails (`error`,
 * `retry`). */
export function useJoinedOwnState(): { own: OwnAccounts | null; error: string | null; retry: () => void } {
  const app = useApp()
  const { list, error, retry } = useJoinedSafesState()
  return { own: list && joinedOwn(app.safeAccount ? getAddress(app.safeAccount.owner) : null, list), error, retry }
}

/** The member's own accounts in the catalog, kept current (useJoinedOwnState): null while unread or
 * if reading fails. */
export function useJoinedOwn(): OwnAccounts | null {
  return useJoinedOwnState().own
}

/** The names the member gave their Safes here (Rename), kept current (useJoinedSafes). Gives a
 * Safe's name by chain and address, or undefined: none given, or the list not read yet. */
export function useSafeNames(): (chain: number, safe: string) => string | undefined {
  const list = useJoinedSafes()
  return (chain, safe) => list?.find((s) => s.chain === chain && s.safe.toLowerCase() === safe.toLowerCase())?.name
}

/** The bar's account while the list of Safes is read (design/components.css, 59): the switcher's
 * own elements at their height, the picture, the name and the address each a placeholder, so the
 * bar and the screen under it stand where they will once it is read. Hidden from a screen reader. */
export function SwitcherReading() {
  return (
    <div class="switcher" aria-hidden="true" data-testid="switcher-reading">
      <span class="switcher__toggle switcher__toggle--copy">
        <span class="placeholder placeholder--pic switcher__picture" />
        <span class="switcher__who">
          <span class="switcher__line">
            <span class="switcher__name">
              <span class="placeholder" style={{ '--placeholder-w': '10ch' }} />
            </span>
          </span>
        </span>
      </span>
      <span class="switcher__meta switcher__copy">
        <span class="placeholder placeholder--muted" style={{ '--placeholder-w': '13ch' }} />
      </span>
    </div>
  )
}

export function SafeSwitch() {
  const app = useApp()
  const inBar = useContext(InBar)
  const owner = app.safeAccount ? getAddress(app.safeAccount.owner) : null
  // the last read, while this switcher reads again: the account stays in the bar (lastRead)
  const kept = lastRead.get(app.env.db)
  const was = kept?.owner === owner ? kept : undefined
  const [list, setList] = useState<JoinedSafe[] | null>(was?.list ?? null)
  const [chosen, setChosen] = useState<Chosen | null>(was?.chosen ?? null)
  const [open, setOpen] = useState(false)
  const [hash, setHash] = useState(location.hash)
  /** whether the member's own wallets the switcher names are created (madeKey); missing: not read */
  const [made, setMade] = useState<{ [key: string]: boolean }>({})
  const [tick, setTick] = useState(0)
  /** the Safes under "Show all" shown, null until it is tapped; the Safe whose own menu is open, or which is being renamed
   * (madeKey) */
  const [all, setAll] = useState<boolean | null>(null)
  const [menuOf, setMenuOf] = useState<string | null>(null)
  const [renaming, setRenaming] = useState<string | null>(null)
  /** after a change, where focus goes: a Safe's own menu's button, or "Show all" where it is gone */
  const [focusTo, setFocusTo] = useState<string | null>(null)
  /** the networks each team Safe was read standing on, with its signers (lib/account-networks.ts), by
   * its address in lower case: its row shows their logos, and whether it is only watched */
  const [stands, setStands] = useState<ReadonlyMap<string, SafeOn[]>>(was?.stands ?? new Map())
  const toggle = useRef<HTMLButtonElement>(null)
  const root = useRef<HTMLDivElement>(null)
  const restId = useId()
  const safesId = useId()
  const menuId = useId()
  // what waits for the signer, read again on each screen and each opening
  const waits = useWaitsForYou(`${hash} ${open}`)

  useEffect(() => {
    const on = () => {
      setHash(location.hash)
      setOpen(false)
    }
    addEventListener('hashchange', on)
    const stop = watchChosen(setChosen)
    return () => {
      removeEventListener('hashchange', on)
      stop()
    }
  }, [])
  // closed, nothing in it stays open
  useEffect(() => {
    if (open) return
    setAll(null)
    setMenuOf(null)
    setRenaming(null)
  }, [open])
  // read again on each screen and each opening: a Safe joined or made meanwhile shows
  useEffect(() => {
    ;(async () => {
      const l = await joinedSafes(app.env.db)
      const c = await currentSafe(app.env.db, l)
      // the list and the account chosen in it together: never one without the other in the bar
      setList(l)
      setChosen(c)
      if (!owner) return
      const teams = [...new Set(l.filter((s) => !isSoloSafe(s.safe, owner)).map((s) => s.safe.toLowerCase()))]
      setStands(new Map(await Promise.all(teams.map(async (t) => [t, await keptSafeNetworks(app.env.db, t)] as const))))
      // whether the member's own wallets are created: those in the list, or the one not in it yet
      const mine = l.filter((s) => isSoloSafe(s.safe, owner))
      const wallets = mine.length ? mine : [{ chain: enabledChains()[0].id, safe: soloSafe(owner) }]
      for (const w of wallets) {
        const k = madeKey(w)
        if (seenMade.has(k)) {
          setMade((m) => (m[k] ? m : { ...m, [k]: true }))
          continue
        }
        ctxFor(app.env.db, w.chain)
          .then((ctx) => isMade(ctx, getAddress(w.safe)))
          .then(
            (yes) => {
              if (yes) seenMade.add(k)
              setMade((m) => (m[k] === yes ? m : { ...m, [k]: yes }))
            },
            () => {},
          )
      }
    })().catch(() => {})
  }, [hash, open, tick])
  // what the bar shows, for the next screen's switcher
  useEffect(() => {
    if (list) lastRead.set(app.env.db, { owner, list, chosen, stands })
  }, [list, chosen, stands])
  // a team Safe's networks, as Home keeps them anew: shown at once
  useEffect(() => watchSafeNetworks(() => setTick((n) => n + 1)), [])
  // a wallet named as not created yet: looked at again now and then while the page is in view
  const waiting = Object.values(made).includes(false)
  useEffect(() => {
    if (!waiting) return
    const t = setInterval(() => {
      if (document.visibilityState === 'visible') setTick((n) => n + 1)
    }, MADE_POLL_MS)
    return () => clearInterval(t)
  }, [waiting])
  useEffect(() => {
    if (!open) return
    const close = (e: MouseEvent) => {
      // the click's path as it was dispatched: a row it changed (Rename, into its form) has left
      // the page by the time the click reaches the document
      if (!e.composedPath().some((n) => (n as Element).classList?.contains('switcher'))) setOpen(false)
    }
    document.addEventListener('click', close)
    return () => document.removeEventListener('click', close)
  }, [open])
  // what the open menu and its scrim cover, inert while it is open: the rest of the screen bar under
  // its row (the head) and the screen under the bar, so neither focus nor a screen reader's cursor
  // reaches them (Screen, ui.tsx; coverUnder; the bar's own menu, in the row, stays)
  useEffect(() => {
    if (!open) return
    const row = root.current?.closest('.screen-bar__row')
    return row ? coverUnder(row) : undefined
  }, [open])
  // focus where a change left it, once the list shows it
  useEffect(() => {
    if (!focusTo || !root.current) return
    const to = root.current.querySelector<HTMLElement>(`[data-more="${focusTo}"]`) ?? root.current.querySelector<HTMLElement>('.switcher__all') ?? toggle.current
    to?.focus()
    setFocusTo(null)
  }, [focusTo, list])

  if (inBar && owner && list === null && switcherShown(hash)) return <SwitcherReading />
  if (!owner || list === null || !switcherShown(hash)) return inBar ? <Mark /> : null
  const own = (s: { safe: Address }) => isSoloSafe(s.safe, owner)
  /** the member's own wallet while it isn't in the list: its address is known before it is created
   * (lib/solo.ts), and the home offers to make it on this chain */
  const wallet = !list.some(own) ? { chain: enabledChains()[0].id, safe: soloSafe(owner) } : null
  /** The member's own Safe, as the home's "Make my Winterlock Wallet" makes it: its screen next. */
  async function makeOwn(e: Event) {
    e.preventDefault()
    setOpen(false)
    const o = await addOwnSafe(app.env.db, owner!)
    go(`/safe/${o.chain}/${o.safe}`)
  }
  /** Whether it is the member's own wallet before its first transaction creates it (#99): in a test
   * id only, as its lines read the same either way. */
  const uncreated = (s: { chain: number; safe: Address }) => own(s) && made[madeKey(s)] === false
  const standing = (s: { safe: Address }) => stands.get(s.safe.toLowerCase()) ?? []
  /** the crossed-out key on a team Safe only watched, on `chain` alone where it is given */
  const watchKey = (s: { safe: Address }, chain?: number) => !own(s) && watchesOnly(standing(s).filter((n) => chain === undefined || n.chain === chain), owner) && <SignKey />
  /** the networks an account is on (lib/account-networks.ts): the wallet every network of the build,
   * a team Safe those the member has it on and those it was read standing on */
  const chainsOf = (s: { chain: number; safe: Address }) => {
    const listed = list.filter((e) => e.safe.toLowerCase() === s.safe.toLowerCase()).map((e) => e.chain)
    const on = accountNetworks(getAddress(s.safe), owner, listed.length ? listed : [s.chain], standing(s).map((n) => n.chain))
    return on.length ? on : [s.chain]
  }
  const lines = (s: { chain: number; safe: Address; name?: string }, chains = chainsOf(s)) => accountLines(s, owner, chains)
  const here = (s: { chain: number; safe: Address }) => !!chosen && chosen.chain === s.chain && chosen.safe.toLowerCase() === s.safe.toLowerCase()
  const shown = chosen ? (list.find((s) => here(s)) ?? chosen) : wallet
  // the bar's indicator: the one network a screen acts on, else every network the account is on
  const acting = actsOn(hash)
  const shownOn = acting !== null ? [acting] : undefined
  const parts = menuParts(list, owner, chosen)
  const reload = async () => setList(await joinedSafes(app.env.db))
  /** the count badge on an account's row where something waits for the signer there, on any of
   * the networks the member has it on */
  const waitMark = (s: { entries: { chain: number; safe: string }[]; hidden?: boolean }) => {
    const n = s.entries.reduce((n, e) => n + waitsIn(waits, e), 0)
    return n > 0 && !s.hidden && <WaitMark n={n} />
  }
  const elsewhere = waitsAmong(waits, list, chosen)
  const underAll = waitsAmong(waits, parts.more.flatMap((r) => r.entries))
  const openMark = <span class="sr-only">{TEXTS.open}</span>
  // "Show all" is open while the account open now is under it, until it is closed
  const showAll = all ?? parts.more.some(here)

  /** Hides a Safe from the list, or shows it again, on each network the member has it on; focus then
   * goes to its menu's button, or to "Show all" where its row went under it. */
  async function hidden(s: MenuRow, on: boolean) {
    try {
      for (const e of s.entries) await hideSafe(app.env.db, e.chain, getAddress(e.safe), on)
      await reload()
    } catch {
      /* not written: the row stays as it was */
    }
    setFocusTo(madeKey(s))
  }

  /** A Safe's own menu: its whole address, then what can be done with it (lib/account-menu.ts). */
  function actionsOf(s: MenuRow): MenuAction[] {
    const k = madeKey(s)
    const address = getAddress(s.safe)
    const of = {
      rename: { label: TEXTS.rename, moves: true, testid: 'safe-rename', run: () => setRenaming(k) },
      // the Check screen for this address on the row's network (screens/check.tsx)
      exposure: { label: TEXTS.exposure, href: `#/check/${s.chain}/${address}`, testid: 'safe-exposure', run: () => cameFrom('check') },
      explorer: { label: TEXTS.explorer, href: explorerUrl(s.chain, address) ?? undefined, external: true, testid: 'safe-explorer' },
      hide: { label: TEXTS.hide, moves: true, testid: 'safe-hide', run: () => hidden(s, true) },
      show: { label: TEXTS.show, moves: true, testid: 'safe-show', run: () => hidden(s, false) },
    }
    return safeActions(s).map((a) => of[a])
  }

  /** A Safe's entry: its row, which opens it, and its own menu; or, while it is renamed, the form,
   * whose name it takes on each network the member has it on. */
  function entry(s: MenuRow) {
    const k = madeKey(s)
    const address = getAddress(s.safe)
    const l = lines(s)
    if (renaming === k)
      return (
        <li class="switcher__entry" key={k}>
          <RenameForm
            name={s.name ?? ''}
            placeholder={TEXTS.team}
            done={async (name) => {
              if (name !== null)
                try {
                  for (const e of s.entries) await renameSafe(app.env.db, e.chain, address, name)
                  await reload()
                } catch {
                  /* not written: the Safe keeps its name */
                }
              setRenaming(null)
              setFocusTo(k)
            }}
          />
        </li>
      )
    return (
      <li class={rowClass('switcher__entry', here(s))} key={k}>
        <a class="list-row list-row--link" href={`#/safe/${s.chain}/${address}`} data-testid="safe-option" data-safe={address} data-hidden={s.hidden ? 'yes' : undefined} aria-current={here(s)} onClick={() => setOpen(false)}>
          <AddrPic address={s.safe} class="switcher__picture" />
          <span class="list-row__main">
            <Who
              lines={l}
              address={address}
              title="list-row__title"
              rowCopy
              tags={
                <>
                  {watchKey(s)}
                  {here(s) && openMark}
                  {waitMark(s)}
                  {s.hidden && <span class="switcher__tag">{TEXTS.hidden}</span>}
                </>
              }
            />
          </span>
        </a>
        <RowCopy address={address} marks={l.chains.length} />
        <Menu
          label={TEXTS.options(l.name)}
          icon="nav-more"
          inline
          open={menuOf === k}
          onOpen={(o) => setMenuOf(o ? k : null)}
          head={<AddrFull value={address} picture={false} testid="safe-menu-address" copyTestid="safe-menu-copy" />}
          actions={actionsOf(s)}
          testid="safe-own-menu"
          buttonTestid="safe-more"
          data={{ more: k }}
        />
      </li>
    )
  }

  /** The member's own wallet's row, one for every network it is on: `listed`, in the list; else not
   * yet, and choosing it puts it there. */
  function walletRow(s: MenuRow | { chain: number; safe: Address }, listed: boolean) {
    const address = getAddress(s.safe)
    const testid = uncreated(s) ? 'menu-uncreated' : undefined
    const l = lines(s)
    return (
      <li class={rowClass('switcher__row', listed && here(s))} key={madeKey(s)}>
        <a
          class="list-row list-row--link"
          href={`#/safe/${s.chain}/${address}`}
          {...(listed
            ? { 'data-testid': 'safe-option', 'data-safe': address, 'aria-current': here(s), onClick: () => setOpen(false) }
            : { 'data-testid': 'menu-wallet', 'data-safe': s.safe, 'data-made': madeKey(s) in made ? (made[madeKey(s)] ? 'yes' : 'no') : '', onClick: makeOwn })}
        >
          <AddrPic address={s.safe} class="switcher__picture" />
          <span class="list-row__main" data-testid={testid}>
            <Who
              lines={l}
              address={address}
              title="list-row__title"
              rowCopy
              tags={
                listed && (
                  <>
                    {here(s) && openMark}
                    {waitMark('entries' in s ? s : { entries: [s] })}
                  </>
                )
              }
            />
          </span>
          {!(listed && here(s)) && <Chevron />}
        </a>
        <RowCopy address={address} marks={l.chains.length} />
      </li>
    )
  }

  return (
    <div
      class="switcher"
      ref={root}
      onKeyDown={(e) => {
        if (e.key === 'Escape' && open) {
          e.preventDefault()
          setOpen(false)
          toggle.current?.focus()
        }
      }}
      onFocusOut={(e) => {
        // Tab past the switcher closes the menu, as the bar's menu closes: focus never lands on
        // what the open menu covers, the head's back control under it
        const to = e.relatedTarget as Node | null
        if (open && to && !root.current?.contains(to)) setOpen(false)
      }}
    >
      <button ref={toggle} type="button" class={`switcher__toggle${shown ? ' switcher__toggle--copy' : ''}`} data-testid="safe-switch" data-safe={chosen?.safe ?? ''} aria-expanded={open} aria-controls={menuId} onClick={() => setOpen(!open)}>
        {shown ? (
          <>
            <AddrPic address={shown.safe} class="switcher__picture" />
            <span class="switcher__who" data-testid={uncreated(shown) ? 'switcher-uncreated' : undefined}>
              <Who
                lines={{ ...lines(shown, shownOn), name: barName(shown, owner) }}
                address={getAddress(shown.safe)}
                title="switcher__name"
                tags={watchKey(shown, acting ?? shown.chain)}
                chevron
                after={elsewhere > 0 && <WaitMark n={elsewhere} more={TEXTS.elsewhere} />}
                copy
              />
            </span>
          </>
        ) : (
          <>
            {inBar && <Mark />}
            <span class="switcher__who">
              <span class="switcher__line">
                <span class="switcher__name">No wallet or Safe yet</span>
                <Chevron class="switcher__chevron" />
              </span>
            </span>
          </>
        )}
      </button>
      {/* the screen under the bar's row dimmed while the menu is open (Max, 17 Dec, Q239;
          design/components.css, 27): a tap on it closes the menu and reaches nothing under it */}
      {open && (
        <div
          class="switcher__scrim"
          aria-hidden="true"
          data-testid="safe-menu-scrim"
          onClick={() => {
            setOpen(false)
            toggle.current?.focus()
          }}
        />
      )}
      {open && (
        <div class="switcher__menu" id={menuId} data-testid="safe-menu">
          <div class="switcher__rows">
            {(wallet || parts.wallets.length > 0) && (
              <ul class="list" aria-label={TEXTS.wallet}>
                {wallet && walletRow(wallet, false)}
                {parts.wallets.map((s) => walletRow(s, true))}
              </ul>
            )}
            {/* second, right under the wallet (Max, 21 Dec, #373; design/components.css, 63) */}
            <ul class="list">
              <li>
                <a class="list-row list-row--link" href="#/check" data-testid="menu-check" onClick={() => setOpen(false)}>
                  <svg class="switcher__icon" aria-hidden="true" focusable="false">
                    <use href={icon('token-show')} />
                  </svg>
                  <span class="list-row__title">{TEXTS.check}</span>
                  <Chevron />
                </a>
              </li>
            </ul>
            <hr class="switcher__rule" />
            <p class="switcher__label" id={safesId}>
              {TEXTS.safes}
            </p>
            {list.length === 0 && !wallet && <p class="switcher__label">None yet.</p>}
            {parts.first.length > 0 && (
              <ul class="list" aria-labelledby={safesId}>
                {parts.first.map(entry)}
              </ul>
            )}
            {parts.more.length > 0 && (
              <>
                <button type="button" class="switcher__all" aria-expanded={showAll} aria-controls={restId} data-testid="safe-all" data-n={parts.more.length} onClick={() => setAll(!showAll)}>
                  {TEXTS.all}
                  <Chevron class="switcher__all-chevron" />
                  {underAll > 0 && <WaitMark n={underAll} />}
                </button>
                {showAll && (
                  <ul class="list" id={restId} aria-labelledby={safesId}>
                    {parts.more.map(entry)}
                  </ul>
                )}
              </>
            )}
            <ul class="list">
              <li>
                <a class="list-row list-row--link" href="#/join" data-testid="menu-add-safe" onClick={() => setOpen(false)}>
                  <span class="list-row__title">{TEXTS.add}</span>
                  <Chevron />
                </a>
              </li>
            </ul>
          </div>
        </div>
      )}
      {/* after the menu, so Tab reaches the open menu first */}
      {shown && <AddressCopy key={shown.safe} address={getAddress(shown.safe)} chains={lines(shown, shownOn).chains} />}
    </div>
  )
}

/** A Safe's new name, in its entry's place: Save keeps it (left empty, its field is marked missing,
 * Q243), Cancel or Escape keeps the old one; `done` gets the name, or null. */
export function RenameForm(props: { name: string; placeholder: string; done: (name: string | null) => void }) {
  const [name, setName] = useState(props.name)
  const need = useMissing()
  useEffect(() => {
    need.input.current?.focus()
    need.input.current?.select()
  }, [])
  return (
    <form
      class="switcher__rename"
      data-testid="safe-rename-form"
      onSubmit={(e) => {
        e.preventDefault()
        // the field is in view, above Save: no scroll
        if (hasName(name)) props.done(name)
        else need.flag(false)
      }}
      onKeyDown={(e) => {
        if (e.key === 'Escape') {
          // the form only, not the switcher
          e.preventDefault()
          e.stopPropagation()
          props.done(null)
        }
      }}
    >
      <NameField label={TEXTS.name} placeholder={props.placeholder} value={name} onValue={setName} need={need} testid="safe-rename-input" />
      <div class="switcher__rename-actions">
        <button type="submit" class="btn btn--primary" data-testid="safe-rename-save">
          {TEXTS.save}
        </button>
        <button type="button" class="btn btn--secondary" data-testid="safe-rename-cancel" onClick={() => props.done(null)}>
          {TEXTS.cancel}
        </button>
      </div>
    </form>
  )
}
