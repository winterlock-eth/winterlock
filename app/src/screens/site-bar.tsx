// The site bar (#181; design/components.css, 48): the site in the active tab of the panel's window
// (lib/site-here.ts), on top of each screen without a foot of its own (ui.tsx, Screen), scrolling
// away with it. One row: the site's icon (from the browser, in the look the play page sets), its
// host as the browser gives it, its subdomains cut at their start and its registrable domain never
// (lib/site-name.ts), then, while the site is connected (lib/dapp-ext.ts, sites), a mark, Details and
// Disconnect; while it isn't, Connect. Details and Connect drop a panel over the screen: the account
// the site sees and its network, which opens that account's home where it isn't the one on screen
// (Q36), and Switch account; or the steps to connect: the wallet, the network, what the site gets.
// The grant is for the origin the browser gave for the tab, never anything the page says, and only
// while that tab still shows it (connectFromBar).

import { useContext, useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { barName } from '../lib/account-menu'
import { type JoinedSafe, addSafe, joinedSafes } from '../lib/admin-join'
import { type NetMark, chainById, enabledChains, netMarkOf } from '../lib/chains'
import { type Chosen, currentSafe, watchChosen } from '../lib/current'
import { type Site, disconnect, grantSite, sites, watchSites } from '../lib/dapp-ext'
import { type IconLook, activeIcon, activeSite, iconLook, watchActiveSite } from '../lib/site-here'
import { type HostParts, type Suffixes, hostParts, letterOf, loadSuffixes, suffixesNow } from '../lib/site-name'
import { isSoloSafe, soloSafe } from '../lib/solo'
import { AddrPic, Chevron, ErrorLine, HASH_WORDS, NetworkMark, SiteSlot, icon } from '../ui'
import { type Choice, choiceWords } from './dapp-ask'
import { useSafeNames } from './switcher'

/** The bar's words, in one place for the wording read. */
export const TEXTS = {
  /** the bar's name for a screen reader */
  region: 'The site in this tab',
  /** after the host, for a screen reader, beside the mark */
  connected: ', connected',
  details: (host: string) => `Details of ${host}`,
  detailsTip: 'Details',
  disconnect: 'Disconnect',
  disconnectName: (host: string) => `Disconnect ${host}`,
  connect: 'Connect',
  connectName: (host: string) => `Connect ${host}`,
  cancel: 'Cancel',
  cancelName: (host: string) => `Cancel connecting ${host}`,
  /** for a screen reader, around the account's line: "Sees Winterlock Wallet on Sepolia" */
  sees: 'Sees ',
  on: ' on ',
  /** after the line, where it opens another account's home */
  switchTo: '. Switch to it',
  switchAccount: 'Switch account',
  /** the steps' titles */
  wallet: 'Choose a wallet',
  network: 'Choose a network',
  gets: 'What the site gets',
  getsWords: 'Sees this account’s address and balances. Asks you before anything is signed or sent.',
  next: 'Next',
  back: 'Back',
  grant: 'Connect',
  reading: 'Reading your accounts…',
  /** the active tab's site changed between the steps and Connect */
  moved: 'This tab shows another site now. Nothing was connected.',
  /** said in a polite live region */
  disconnected: (host: string) => `${host} disconnected`,
  connectedTo: (host: string) => `${host} connected`,
}

/** A site's host as the bar shows it: no scheme and no path, the port where it has one. The
 * browser gives a host in other scripts as punycode, and so does the bar. */
export function hostOf(origin: string): string {
  try {
    return new URL(origin).host || origin
  } catch {
    return origin
  }
}

/** Whether the bar may stand on the screen at `hash` (location.hash): not over a site's request,
 * which decides for one account, nor on the join screens, where a Safe is added, nor on the screens
 * whose foot is what they are for, a transaction to sign, Send and its review and the batch, which
 * show it once they have read. Any other screen with a foot of its own hides it too (ui.tsx). */
export const siteBarShown = (hash: string) =>
  hash !== '#/dapp' && hash !== '#/join' && !hash.startsWith('#/join/') && !/^#\/safe\/[^/]+\/[^/]+\/(tx|send|batch)(\/|$)/.test(hash)

/** The account on screen: the one a Safe's screens are for (#/safe/<chain>/<address>/…), else the
 * chosen one, which the home shows. */
export function accountOnScreen(hash: string, chosen: Chosen | null): Chosen | null {
  const m = /^#\/safe\/(\d+)\/(0x[0-9a-fA-F]{40})(\/|$)/.exec(hash)
  return m ? { chain: Number(m[1]), safe: getAddress(m[2]) } : chosen
}

/** An account on a network, as the bar names it. */
export interface BarAccount {
  chain: number
  safe: Address
  /** the account as the switcher names it: "Winterlock Wallet", "Safe: Treasury", "Safe" */
  name: string
  network: string
  mark: NetMark | null
  /** the member's own Winterlock Wallet: its picture takes the badge */
  own: boolean
  /** not the account on screen: its line opens that account's home */
  other: boolean
}

/** The account `s.safe` on `s.chain`, for the member `owner`, with the name the member gave it, and
 * whether it is the account on screen. */
export function barAccount(s: { chain: number; safe: Address }, owner: Address, name: string | undefined, onScreen: Chosen | null): BarAccount {
  const safe = getAddress(s.safe)
  return {
    chain: s.chain,
    safe,
    name: barName({ chain: s.chain, safe, name }, owner),
    network: chainById(s.chain).name,
    mark: netMarkOf(s.chain),
    own: isSoloSafe(safe, owner),
    other: !onScreen || onScreen.chain !== s.chain || !isAddressEqual(onScreen.safe, safe),
  }
}

/** What the bar says of the site in the active tab: its origin as the browser gives it, its host in
 * two parts by the list `suffixes`, and the account it is connected to, none where it isn't. */
export interface BarSite {
  origin: string
  host: string
  parts: HostParts
  account: BarAccount | null
}

export function barSite(origin: string, account: BarAccount | null, suffixes: Suffixes | null): BarSite {
  return { origin, host: hostOf(origin), parts: hostParts(origin, suffixes), account }
}

/** An account the site may connect to, and the networks it may connect on. */
export interface BarChoice extends Choice {
  chains: number[]
}

/** The accounts to choose from: the member's Winterlock Wallet first, on every network `chains`
 * names, even before it is made there; then each Safe the switcher lists, once, on the networks
 * the member added it on. */
export function barChoices(joined: JoinedSafe[], owner: Address, chains: number[]): BarChoice[] {
  const own = soloSafe(owner)
  const out: BarChoice[] = [{ safe: own, wallet: true, name: joined.find((s) => isAddressEqual(s.safe, own))?.name, chains: [...chains] }]
  for (const s of joined) {
    if (s.hidden || isAddressEqual(s.safe, own) || !chains.includes(s.chain)) continue
    const c = out.find((x) => isAddressEqual(x.safe, s.safe))
    if (c) {
      if (!c.chains.includes(s.chain)) c.chains.push(s.chain)
    } else out.push({ safe: getAddress(s.safe), wallet: false, name: s.name, chains: [s.chain] })
  }
  return out
}

/** Connects the site at `origin`, the active tab's as the bar showed it, to `safe` on `chain`.
 * Refused where the active tab shows another site now (activeSite, the browser's word); the
 * member's own wallet joins the switcher's list on that network, as a site's request adds it. */
export async function connectFromBar(db: IDBDatabase, owner: Address, origin: string, chain: number, safe: Address): Promise<void> {
  if (activeSite() !== origin) throw new Error(TEXTS.moved)
  if (isSoloSafe(safe, owner)) await addSafe(db, chain, safe, true)
  await grantSite(db, origin, chain, safe)
}

/** What the bar has open under its row: nothing, Details, or a step of connecting. */
export type Step = 'wallet' | 'network' | 'gets'
export type Open = null | 'details' | Step

/** The connect steps' state: the accounts (null while they are read), the one picked, its network. */
export interface Flow {
  choices: BarChoice[] | null
  pick: Address | null
  chain: number | null
  busy: boolean
  error: string | null
}

/** What each tap does. */
export interface BarActions {
  toggle(): void
  disconnect(): void
  connect(): void
  switchAccount(): void
  pick(safe: Address): void
  pickChain(chain: number): void
  next(): void
  back(): void
  grant(): void
  iconFailed(): void
}

const PANEL = 'site-bar-panel'
const TITLE = 'site-bar-title'
const TOGGLE = 'site-bar-toggle'

/** The site's icon: the favicon in the look chosen, or its letter disc. Decoration. */
function SiteIcon(props: { look: IconLook; src: string | null; parts: HostParts; onError(): void }) {
  if (!props.src || props.look === 'letter')
    return (
      <span class="site-icon site-icon--letter" aria-hidden="true" data-testid="site-icon" data-look="letter">
        {letterOf(props.parts)}
      </span>
    )
  return (
    <span class={`site-icon site-icon--${props.look}`} aria-hidden="true" data-testid="site-icon" data-look={props.look}>
      <img src={props.src} alt="" width={16} height={16} referrerpolicy="no-referrer" onError={props.onError} />
    </span>
  )
}

/** The duotone the tinted look draws with: sky (--stratum-sky, #2E5590) in the shadows and dusk
 * (--stratum-dusk, #E8B6C2) in the lights, as numbers, which an SVG filter needs. */
function Duotone() {
  return (
    <svg class="site-icon__filters" aria-hidden="true" focusable="false">
      <filter id="site-icon-duotone" color-interpolation-filters="sRGB">
        <feColorMatrix type="matrix" values="0.2126 0.7152 0.0722 0 0 0.2126 0.7152 0.0722 0 0 0.2126 0.7152 0.0722 0 0 0 0 0 1 0" />
        <feComponentTransfer>
          <feFuncR type="table" tableValues="0.1804 0.9098" />
          <feFuncG type="table" tableValues="0.3333 0.7137" />
          <feFuncB type="table" tableValues="0.5647 0.7608" />
        </feComponentTransfer>
      </filter>
    </svg>
  )
}

/** The account's line: its picture, its name, the network's mark and name; a link to its home
 * where `link` and it isn't the account on screen. */
function AccountLine(props: { a: BarAccount; link: boolean }) {
  const a = props.a
  const words = (
    <>
      <AddrPic address={a.safe} size={24} hash={a.own} />
      <span class="site-bar__name">
        <span class="sr-only">{TEXTS.sees}</span>
        {a.name}
      </span>
      <span class="site-bar__network" data-testid="site-bar-network" data-chain={String(a.chain)}>
        <span aria-hidden="true">·</span>
        <span class="sr-only">{TEXTS.on}</span>
        <NetworkMark mark={a.mark} tip={a.network} />
        {a.network}
      </span>
      {a.own && <span class="sr-only">, {HASH_WORDS}</span>}
    </>
  )
  return props.link && a.other ? (
    <a class="site-bar__account" href={`#/safe/${a.chain}/${a.safe}`} data-testid="site-bar-account" data-other="yes" data-safe={a.safe}>
      {words}
      <Chevron class="site-bar__chevron" />
      <span class="sr-only">{TEXTS.switchTo}</span>
    </a>
  ) : (
    <p class="site-bar__account" data-testid="site-bar-account" data-other={props.link ? 'no' : undefined} data-safe={a.safe}>
      {words}
    </p>
  )
}

/** A step's title, which takes focus as the step shows. */
function Title(props: { text: string }) {
  return (
    <p class="site-bar__title" id={TITLE} tabindex={-1} data-testid="site-bar-title">
      {props.text}
    </p>
  )
}

/** The buttons under a step. */
function Actions(props: { primary: string; testid: string; onPrimary(): void; onBack?: () => void; busy?: boolean }) {
  return (
    <div class="site-bar__actions">
      <button type="button" class="btn btn--primary" data-testid={props.testid} disabled={props.busy} aria-busy={props.busy ? 'true' : undefined} onClick={props.onPrimary}>
        {props.primary}
      </button>
      {props.onBack && (
        <button type="button" class="btn btn--secondary" data-testid="site-bar-back" disabled={props.busy} onClick={props.onBack}>
          {TEXTS.back}
        </button>
      )}
    </div>
  )
}

/** A network to choose, its mark and its name. */
function NetworkWords(props: { chain: number }) {
  const name = chainById(props.chain).name
  return (
    <span class="site-bar__network">
      <NetworkMark mark={netMarkOf(props.chain)} tip={name} />
      {name}
    </span>
  )
}

/** The connect steps, in the panel: one choice shows as its row, with no radio. */
function FlowPanel(props: { step: Step; flow: Flow; owner: Address; onScreen: Chosen | null; on: BarActions }) {
  const { flow, on } = props
  const choices = flow.choices
  const picked = choices?.find((c) => !!flow.pick && isAddressEqual(c.safe, flow.pick))
  if (!choices || !picked)
    return (
      <>
        <p class="site-bar__gets" data-testid="site-bar-reading">
          {TEXTS.reading}
        </p>
        <ErrorLine error={flow.error} />
      </>
    )
  if (props.step === 'wallet')
    return (
      <>
        <Title text={TEXTS.wallet} />
        {choices.length === 1 ? (
          <p class="addr-pic-named" data-testid="site-bar-choice" data-value={choices[0].safe} data-picked="yes">
            {choiceWords(choices[0])}
          </p>
        ) : (
          <fieldset class="choice-group" aria-labelledby={TITLE}>
            {choices.map((c) => (
              <label key={c.safe} class="choice choice--account">
                <input type="radio" name="site-bar-wallet" data-testid="site-bar-choice" data-value={c.safe} data-picked={c === picked ? 'yes' : undefined} checked={c === picked} onChange={() => on.pick(c.safe)} />
                <span class="addr-pic-named">{choiceWords(c)}</span>
              </label>
            ))}
          </fieldset>
        )}
        <Actions primary={TEXTS.next} testid="site-bar-next" onPrimary={on.next} />
      </>
    )
  if (props.step === 'network')
    return (
      <>
        <Title text={TEXTS.network} />
        {picked.chains.length === 1 ? (
          <p class="site-bar__account" data-testid="site-bar-chain" data-value={String(picked.chains[0])} data-picked="yes">
            <NetworkWords chain={picked.chains[0]} />
          </p>
        ) : (
          <fieldset class="choice-group" aria-labelledby={TITLE}>
            {picked.chains.map((c) => (
              <label key={c} class="choice">
                <input type="radio" name="site-bar-network" data-testid="site-bar-chain" data-value={String(c)} data-picked={c === flow.chain ? 'yes' : undefined} checked={c === flow.chain} onChange={() => on.pickChain(c)} />
                <NetworkWords chain={c} />
              </label>
            ))}
          </fieldset>
        )}
        <Actions primary={TEXTS.next} testid="site-bar-next" onPrimary={on.next} onBack={on.back} />
      </>
    )
  const chain = flow.chain !== null && picked.chains.includes(flow.chain) ? flow.chain : picked.chains[0]
  return (
    <>
      <Title text={TEXTS.gets} />
      <AccountLine a={barAccount({ chain, safe: picked.safe }, props.owner, picked.name, props.onScreen)} link={false} />
      <p class="site-bar__gets" data-testid="site-bar-gets">
        {TEXTS.getsWords}
      </p>
      <ErrorLine error={flow.error} />
      <Actions primary={TEXTS.grant} testid="site-bar-grant" onPrimary={on.grant} onBack={on.back} busy={flow.busy} />
    </>
  )
}

/** The bar for `site`: its row, and the panel open under it. */
export function SiteBarView(props: { site: BarSite; look: IconLook; icon: string | null; open: Open; flow: Flow | null; owner: Address; onScreen: Chosen | null; on: BarActions }) {
  const { site: s, on, open } = props
  const a = s.account
  const stepping = open !== null && open !== 'details'
  return (
    <section class="site-bar stratum--night stratum--grain" aria-label={TEXTS.region} data-testid="site-bar" data-origin={s.origin} data-connected={a ? 'yes' : 'no'} data-open={open ?? undefined}>
      {props.look === 'tint' && <Duotone />}
      <div class="site-bar__row">
        <SiteIcon look={props.look} src={props.icon} parts={s.parts} onError={on.iconFailed} />
        <p class="site-bar__site">
          <span class="site-bar__host" title={s.origin} data-testid="site-bar-host">
            {s.parts.sub && (
              <span class="site-bar__sub">
                <bdi dir="ltr">{s.parts.sub}</bdi>
              </span>
            )}
            <span class="site-bar__domain">{s.parts.domain}</span>
          </span>
          {a && (
            <>
              <span class="site-bar__mark" aria-hidden="true" data-testid="site-bar-mark" />
              <span class="sr-only">{TEXTS.connected}</span>
            </>
          )}
        </p>
        {a ? (
          <>
            <button
              type="button"
              class="menu-button site-bar__expand"
              id={TOGGLE}
              aria-expanded={open !== null ? 'true' : 'false'}
              aria-controls={PANEL}
              aria-label={TEXTS.details(s.host)}
              title={TEXTS.detailsTip}
              data-testid="site-bar-expand"
              onClick={on.toggle}
            >
              <Chevron class="menu-button__icon site-bar__chevron" />
            </button>
            <button type="button" class="menu-button site-bar__disconnect" aria-label={TEXTS.disconnectName(s.host)} title={TEXTS.disconnect} data-testid="site-bar-disconnect" onClick={on.disconnect}>
              <svg class="menu-button__icon" aria-hidden="true" focusable="false">
                <use href={icon('site-disconnect')} />
              </svg>
            </button>
          </>
        ) : (
          <button
            type="button"
            class="btn btn--secondary site-bar__connect"
            id={TOGGLE}
            aria-expanded={stepping ? 'true' : 'false'}
            aria-controls={PANEL}
            aria-label={stepping ? TEXTS.cancelName(s.host) : TEXTS.connectName(s.host)}
            data-testid="site-bar-connect"
            onClick={on.connect}
          >
            {stepping ? TEXTS.cancel : TEXTS.connect}
          </button>
        )}
      </div>
      {open !== null && (
        <div class="site-bar__panel stratum--night stratum--grain" id={PANEL} data-testid="site-bar-panel">
          {open === 'details' ? (
            a && (
              <>
                <AccountLine a={a} link />
                <div class="site-bar__actions">
                  <button type="button" class="btn btn--secondary" data-testid="site-bar-switch" onClick={on.switchAccount}>
                    {TEXTS.switchAccount}
                  </button>
                </div>
              </>
            )
          ) : (
            props.flow && <FlowPanel step={open} flow={props.flow} owner={props.owner} onScreen={props.onScreen} on={on} />
          )}
        </div>
      )}
    </section>
  )
}

/** The network a step stands on for `pick`: `want` where the account is on it, else its first. */
export const chainFor = (pick: BarChoice | undefined, want: number | null | undefined): number | null => (pick ? (want && pick.chains.includes(want) ? want : pick.chains[0]) : null)

/** The bar as the screen places it (ui.tsx, SiteSlot), kept current: the active tab's site and
 * icon, the connected sites, the screen and the account chosen. With no site in the active tab,
 * only the live region that says a site was connected or disconnected. */
export function SiteBar() {
  const app = useApp()
  const slot = useContext(SiteSlot)
  const names = useSafeNames()
  const [origin, setOrigin] = useState(activeSite)
  const [favicon, setFavicon] = useState(activeIcon)
  const [broken, setBroken] = useState<string | null>(null)
  const [look, setLook] = useState<IconLook>('colour')
  const [suffixes, setSuffixes] = useState(suffixesNow)
  const [list, setList] = useState<Site[] | null>(null)
  const [n, setN] = useState(0)
  const [hash, setHash] = useState(location.hash)
  const [chosen, setChosen] = useState<Chosen | null>(null)
  const [said, setSaid] = useState('')
  const [open, setOpen] = useState<Open>(null)
  const [flow, setFlow] = useState<Flow | null>(null)
  const close = () => {
    setOpen(null)
    setFlow(null)
  }
  useEffect(() => {
    const on = () => setHash(location.hash)
    addEventListener('hashchange', on)
    const here = () => {
      setOrigin(activeSite())
      setFavicon(activeIcon())
    }
    const stops = [watchActiveSite(here), watchSites(() => setN((x) => x + 1)), watchChosen(setChosen)]
    // a change between the first render and these watchers told no one
    here()
    iconLook(app.env.db).then(setLook, () => {})
    loadSuffixes().then(setSuffixes, () => {})
    return () => {
      removeEventListener('hashchange', on)
      for (const f of stops) f()
    }
  }, [])
  useEffect(() => {
    let live = true
    sites(app.env.db).then(
      (l) => live && setList(l),
      () => {},
    )
    return () => {
      live = false
    }
  }, [n])
  useEffect(() => {
    let live = true
    joinedSafes(app.env.db)
      .then((l) => currentSafe(app.env.db, l))
      .then(
        (c) => live && setChosen(c),
        () => {},
      )
    return () => {
      live = false
    }
  }, [hash])
  // another site in the tab, or another screen: the panel closes
  useEffect(close, [origin, hash])
  // a step shown: its title takes focus; Escape, or a tap outside the bar, closes the panel
  const shown = open !== null && open !== 'details' && !!flow?.choices
  useEffect(() => {
    if (open === null) return
    if (shown) document.getElementById(TITLE)?.focus()
    const key = (e: KeyboardEvent) => {
      if (e.key !== 'Escape') return
      close()
      document.getElementById(TOGGLE)?.focus()
    }
    const outside = (e: PointerEvent) => {
      if (!(e.target instanceof Element) || !e.target.closest('[data-testid="site-bar"]')) close()
    }
    addEventListener('keydown', key)
    addEventListener('pointerdown', outside)
    return () => {
      removeEventListener('keydown', key)
      removeEventListener('pointerdown', outside)
    }
  }, [open, shown])

  const owner = app.adminDevice ? getAddress(app.adminDevice.owner) : null
  const told = (
    <span class="sr-only" aria-live="polite">
      {said}
    </span>
  )
  if (!slot || !owner || !origin || !list || !siteBarShown(hash)) return told
  const onScreen = accountOnScreen(hash, chosen)
  const connected = list.find((x) => x.origin === origin)
  const account = connected ? barAccount(connected, owner, names(connected.chain, connected.safe), onScreen) : null
  const s = barSite(origin, account, suffixes)

  /** Opens the steps on the account and network `from` names, where the member has them. */
  function startFlow(from: Chosen | null) {
    setOpen('wallet')
    setFlow({ choices: null, pick: null, chain: null, busy: false, error: null })
    joinedSafes(app.env.db).then(
      (joined) => {
        const choices = barChoices(joined, owner!, enabledChains().map((c) => c.id))
        const pick = (from && choices.find((c) => isAddressEqual(c.safe, from.safe) && c.chains.includes(from.chain))) || choices[0]
        setFlow({ choices, pick: pick.safe, chain: chainFor(pick, from?.chain), busy: false, error: null })
      },
      (e) => setFlow((f) => f && { ...f, error: e instanceof Error ? e.message : String(e) }),
    )
  }
  const choiceOf = (f: Flow | null, safe: Address | null) => f?.choices?.find((c) => !!safe && isAddressEqual(c.safe, safe))
  const on: BarActions = {
    toggle: () => (open === null ? setOpen('details') : close()),
    disconnect: () =>
      disconnect(app.env.db, s.origin).then(
        () => setSaid(TEXTS.disconnected(s.host)),
        () => {},
      ),
    connect: () => (open !== null ? close() : startFlow(onScreen)),
    switchAccount: () => startFlow(account),
    pick: (safe) => setFlow((f) => f && { ...f, pick: safe, chain: chainFor(choiceOf(f, safe), f.chain), error: null }),
    pickChain: (chain) => setFlow((f) => f && { ...f, chain, error: null }),
    next: () => setOpen((o) => (o === 'wallet' ? 'network' : 'gets')),
    back: () => {
      setFlow((f) => f && { ...f, error: null })
      setOpen((o) => (o === 'gets' ? 'network' : 'wallet'))
    },
    grant: () => {
      const pick = choiceOf(flow, flow?.pick ?? null)
      const chain = chainFor(pick, flow?.chain)
      if (!pick || chain === null || flow?.busy) return
      setFlow((f) => f && { ...f, busy: true, error: null })
      connectFromBar(app.env.db, owner, s.origin, chain, pick.safe).then(
        () => {
          close()
          setSaid(TEXTS.connectedTo(s.host))
        },
        (e) => setFlow((f) => f && { ...f, busy: false, error: e instanceof Error ? e.message : String(e) }),
      )
    },
    iconFailed: () => setBroken(favicon),
  }
  return (
    <>
      <SiteBarView site={s} look={look} icon={favicon && favicon !== broken ? favicon : null} open={open} flow={flow} owner={owner} onScreen={onScreen} on={on} />
      {told}
    </>
  )
}
