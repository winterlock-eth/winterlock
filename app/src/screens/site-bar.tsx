// The site bar (#181; design/components.css, 48): the site in the active tab of the panel's window
// (lib/site-here.ts), on top of each screen without a foot of its own (ui.tsx, Screen), scrolling
// away with it. One row: the site's icon (from the browser, tinted in the duotone), its host as the
// browser gives it, on two lines at most, its subdomains cut at their start past that
// and its registrable domain never (lib/site-name.ts), the whole host on a tap or hover where it is
// cut; then, while the site is connected (lib/dapp-ext.ts, sites), a mark, Details and Disconnect;
// while it isn't, a small Connect. Details and Connect drop a panel over the screen: the account the
// site sees and its network, a tap on it opening the choice of another account; or the steps to
// connect: the wallet, the network (each with its logo; skipped where the account is on one), what
// the site gets. The grant is for the origin the browser gave for the tab, never anything the page
// says, and only while that tab still shows it (connectFromBar). A site's own request to connect
// (screens/dapp-ask.tsx, #261) shows the site as the row does (SiteHead) and the same steps
// (FlowPanel), with Cancel on each, which refuses the request.

import { useContext, useEffect, useLayoutEffect, useRef, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { barName } from '../lib/account-menu'
import { shownAs, shownName } from '../lib/account-networks'
import { type JoinedSafe, addSafe, joinedSafes } from '../lib/safe-list'
import { type NetMark, netMarkOf } from '../lib/chains'
import { type Chosen, currentSafe, watchChosen } from '../lib/current'
import { type Site, disconnect, grantSite, sites, watchSites } from '../lib/dapp-ext'
import { connectNetworks, networkName } from '../lib/site-chains'
import { activeIcon, activeSite, cachedIcon, watchActiveSite } from '../lib/site-here'
import { type HostParts, type Suffixes, cutSub, hostParts, letterOf, loadSuffixes, suffixesNow } from '../lib/site-name'
import { isSoloSafe, soloSafe } from '../lib/solo'
import { AddrPic, Chevron, ErrorLine, NetworkMark, SiteSlot, icon } from '../ui'
import { type Choice, choiceWords } from './dapp-ask'
import { useSafeNames } from './switcher'
import { accountName } from '../lib/wallet-view'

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
  /** after Details' line, which opens the choice of another account */
  choose: '. Choose another account',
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
  /** a site's own request for a network the account chosen isn't on, on the network step */
  asked: (network: string) => `The site asked for ${network}. This account isn’t on it.`,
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
  /** Whether this is the member's own Winterlock Wallet, used for naming only. */
  own: boolean
}

/** The account `s.safe` on `s.chain`, for the member `owner`, with the name the member gave it. */
export function barAccount(s: { chain: number; safe: Address }, owner: Address, name: string | undefined): BarAccount {
  const safe = getAddress(s.safe)
  return {
    chain: s.chain,
    safe,
    name: barName({ chain: s.chain, safe, name }, owner),
    network: shownName(s.chain),
    mark: netMarkOf(shownAs(s.chain)),
    own: isSoloSafe(safe, owner),
  }
}

/** `a` named as the member's own wallet where the choice `c` is it (`wallet`), as the flat wallet's
 * Safe is, whose owner isn't the one its address derives from (lib/solo.ts); as it was elsewhere. */
export const ownAccount = (a: BarAccount, c: Choice): BarAccount => (c.wallet ? { ...a, name: accountName(true, c.name), own: true } : a)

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
 * names, even before it is made there; then each Safe the switcher lists, once, on the networks the
 * member added it on. */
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

/** Whether the account `pick` takes the network step: where it is on more than one network (Q92);
 * on a site's own request for a network (`asked`), only where the account isn't on that one. */
const networkStep = (pick: BarChoice | undefined, asked: number | null): boolean => !!pick && (asked !== null ? !pick.chains.includes(asked) : pick.chains.length > 1)

/** The step after `step` for the account `pick`: the network where it takes that step, else what
 * the site gets. */
export const stepAfter = (step: Step, pick: BarChoice | undefined, asked: number | null = null): Step => (step === 'wallet' && networkStep(pick, asked) ? 'network' : 'gets')

/** The step before `step` for the account `pick`, skipping the network where it was skipped. */
export const stepBefore = (step: Step, pick: BarChoice | undefined, asked: number | null = null): Step => (step === 'gets' && networkStep(pick, asked) ? 'network' : 'wallet')

/** The connect steps' state: the accounts (null while they are read), the one picked, its network. */
export interface Flow {
  choices: BarChoice[] | null
  pick: Address | null
  chain: number | null
  busy: boolean
  error: string | null
}

/** The account picked in `f`, among its choices. */
export const choiceOf = (f: Flow | null, safe: Address | null): BarChoice | undefined => f?.choices?.find((c) => !!safe && isAddressEqual(c.safe, safe))

/** The connect steps' first state for the member `owner`: the accounts to choose from, and the one
 * picked: the account `from` names where the member has it on that network, else the first; where
 * a site asked for a network (`asked`), only an account on it, else the first, on it where the
 * account is. */
export async function firstFlow(db: IDBDatabase, owner: Address, from: Chosen | null, asked: number | null = null): Promise<Flow> {
  const choices = barChoices(await joinedSafes(db), owner, connectNetworks())
  const on = (c: BarChoice) => asked === null || c.chains.includes(asked)
  const pick = choices.find((c) => !!from && isAddressEqual(c.safe, from.safe) && c.chains.includes(from.chain) && on(c)) ?? choices.find(on) ?? choices[0]
  return { choices, pick: pick.safe, chain: chainFor(pick, asked ?? from?.chain), busy: false, error: null }
}

/** What each tap does. */
export interface BarActions {
  toggle(): void
  disconnect(): void
  connect(): void
  /** none where the site sees the one account there is (the flat wallet's site bar) */
  switchAccount?(): void
  pick(safe: Address): void
  pickChain(chain: number): void
  next(): void
  back(): void
  grant(): void
  iconFailed(): void
}

/** What a tap in the connect steps does; `cancel`, on a site's own request, a Cancel on each step. */
export type StepActions = Pick<BarActions, 'pick' | 'pickChain' | 'next' | 'back' | 'grant'> & { cancel?: () => void }

const PANEL = 'site-bar-panel'
const TITLE = 'site-bar-title'
const TOGGLE = 'site-bar-toggle'

/** The step shown takes focus at its title. */
export const focusStep = () => document.getElementById(TITLE)?.focus()

/** The site's icon: the favicon, tinted in the duotone (Duotone), or its letter disc where there is
 * none. Decoration. */
function SiteIcon(props: { src: string | null; parts: HostParts; onError(): void }) {
  if (!props.src)
    return (
      <span class="site-icon site-icon--letter" aria-hidden="true" data-testid="site-icon">
        {letterOf(props.parts)}
      </span>
    )
  return (
    <span class="site-icon" aria-hidden="true" data-testid="site-icon">
      <img src={props.src} alt="" width={16} height={16} referrerpolicy="no-referrer" onError={props.onError} />
    </span>
  )
}

/** The duotone the favicon is tinted in: sky (--stratum-sky, #2E5590) in the shadows and dusk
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

/** A network's logo where the design copy has one, else a test network's mark (ui.tsx,
 * NetworkMark): decoration, its name in its tip and in the words beside it. */
function NetLogo(props: { chain: number; size: 16 | 24 }) {
  return <NetworkMark chain={props.chain} size={props.size} />
}

/** The account's line: its picture, its name, the network's logo and name. In Details (`onChoose`)
 * it is a button with a chevron after the network: a tap opens the choice of another account. */
function AccountLine(props: { a: BarAccount; onChoose?: () => void }) {
  const a = props.a
  const words = (
    <>
      <AddrPic address={a.safe} size={24} />
      <span class="site-bar__name">
        <span class="sr-only">{TEXTS.sees}</span>
        {a.name}
      </span>
      <span class="site-bar__network" data-testid="site-bar-network" data-chain={String(a.chain)}>
        <span aria-hidden="true">·</span>
        <span class="sr-only">{TEXTS.on}</span>
        <NetLogo chain={a.chain} size={16} />
        {a.network}
        {props.onChoose && <Chevron class="site-bar__chevron" />}
      </span>
    </>
  )
  return props.onChoose ? (
    <button type="button" class="site-bar__account" data-testid="site-bar-account" data-safe={a.safe} onClick={props.onChoose}>
      {words}
      <span class="sr-only">{TEXTS.choose}</span>
    </button>
  ) : (
    <p class="site-bar__account" data-testid="site-bar-account" data-safe={a.safe}>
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

/** A site's own request's Cancel, which refuses it: the request's Reject (dapp-reject), so it works
 * at once while the request's other buttons wait (screens/dapp-ask.tsx, AskGuard). */
function Cancel(props: { onCancel(): void; busy?: boolean }) {
  return (
    <button type="button" class="btn btn--secondary" data-testid="dapp-reject" disabled={props.busy} onClick={props.onCancel}>
      {TEXTS.cancel}
    </button>
  )
}

/** The buttons under a step: its own, Back where there is a step before, and Cancel on a site's
 * own request. */
function Actions(props: { primary: string; testid: string; onPrimary(): void; onBack?: () => void; onCancel?: () => void; busy?: boolean }) {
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
      {props.onCancel && <Cancel onCancel={props.onCancel} busy={props.busy} />}
    </div>
  )
}

/** A network to choose: its logo and its name. */
function NetworkWords(props: { chain: number }) {
  return (
    <span class="site-bar__net">
      <NetLogo chain={props.chain} size={24} />
      {networkName(props.chain)}
    </span>
  )
}

/** The connect steps, in the bar's panel or on a site's own request (`asked`, the network it asked
 * for, if any): one account shows as its row, with no radio; the network step shows only where the
 * account takes it (stepAfter), with a word where the site asked for a network the account isn't on. */
export function FlowPanel(props: { step: Step; flow: Flow; owner: Address; on: StepActions; asked?: number | null }) {
  const { flow, on } = props
  const asked = props.asked ?? null
  const choices = flow.choices
  const picked = choiceOf(flow, flow.pick)
  if (!choices || !picked)
    return (
      <>
        <p class="site-bar__gets" data-testid="site-bar-reading">
          {TEXTS.reading}
        </p>
        <ErrorLine error={flow.error} />
        {on.cancel && (
          <div class="site-bar__actions">
            <Cancel onCancel={on.cancel} />
          </div>
        )}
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
        <Actions primary={TEXTS.next} testid="site-bar-next" onPrimary={on.next} onCancel={on.cancel} />
      </>
    )
  if (props.step === 'network')
    return (
      <>
        <Title text={TEXTS.network} />
        {asked !== null && !picked.chains.includes(asked) && (
          <p class="site-bar__gets" data-testid="site-bar-asked" data-chain={String(asked)}>
            {TEXTS.asked(networkName(asked))}
          </p>
        )}
        <fieldset class="choice-group" aria-labelledby={TITLE}>
          {picked.chains.map((c) => (
            <label key={c} class="choice choice--network">
              <input type="radio" name="site-bar-network" data-testid="site-bar-chain" data-value={String(c)} data-picked={c === flow.chain ? 'yes' : undefined} checked={c === flow.chain} onChange={() => on.pickChain(c)} />
              <NetworkWords chain={c} />
            </label>
          ))}
        </fieldset>
        <Actions primary={TEXTS.next} testid="site-bar-next" onPrimary={on.next} onBack={on.back} onCancel={on.cancel} />
      </>
    )
  const chain = flow.chain !== null && picked.chains.includes(flow.chain) ? flow.chain : picked.chains[0]
  return (
    <>
      <Title text={TEXTS.gets} />
      <AccountLine a={ownAccount(barAccount({ chain, safe: picked.safe }, props.owner, picked.name), picked)} />
      <p class="site-bar__gets" data-testid="site-bar-gets">
        {TEXTS.getsWords}
      </p>
      <ErrorLine error={flow.error} />
      <Actions primary={TEXTS.grant} testid="site-bar-grant" onPrimary={on.grant} onBack={on.back} onCancel={on.cancel} busy={flow.busy} />
    </>
  )
}

/** How the host fits its room: how many characters of its subdomains are cut from their start
 * (cutSub), and whether its registrable domain stays on one line, where one line holds it. */
export interface HostFit {
  cut: number
  line: boolean
}

/** The host whole, as it fits where nothing is measured. */
export const WHOLE: HostFit = { cut: 0, line: true }

/** The host's words with a break allowed after each dot, so a long host wraps between its labels. */
function Labels(props: { text: string }) {
  return <>{props.text.split(/(?<=\.)/).flatMap((p, i) => (i ? [<wbr key={i} />, p] : [p]))}</>
}

/** The site's host as it fits (`fit`): its subdomains, "…" in place of their start where they are
 * cut, and its registrable domain. Cut, it is a term's label (design/components.css, "Terms"): a
 * tap or hover shows the whole host in its tip, and a screen reader hears the whole host. */
function Host(props: { parts: HostParts; host: string; fit: HostFit }) {
  const { parts, fit } = props
  const sub = fit.cut > 0 ? `…${parts.sub.slice(fit.cut)}` : parts.sub
  const words = (
    <>
      {sub && (
        <>
          <span class="site-bar__sub">
            <Labels text={sub} />
          </span>
          <wbr />
        </>
      )}
      <span class={fit.line ? 'site-bar__domain site-bar__domain--line' : 'site-bar__domain'}>
        <Labels text={parts.domain} />
      </span>
    </>
  )
  if (fit.cut === 0)
    return (
      <span class="site-bar__host" data-testid="site-bar-host">
        {words}
      </span>
    )
  return (
    <span class="term site-bar__term">
      <button type="button" class="term__label site-bar__host" data-testid="site-bar-host" data-cut={String(fit.cut)}>
        <span aria-hidden="true">{words}</span>
        <span class="sr-only">{props.host}</span>
      </button>
      <span class="term__tip site-bar__full" aria-hidden="true" data-testid="site-bar-full">
        <Labels text={props.host} />
      </span>
    </span>
  )
}

/** The bar for `site`: its row, and the panel open under it. */
export function SiteBarView(props: { site: BarSite; icon: string | null; open: Open; flow: Flow | null; owner: Address; on: BarActions; fit?: HostFit }) {
  const { site: s, on, open } = props
  const a = s.account
  const stepping = open !== null && open !== 'details'
  return (
    <section class="site-bar stratum--night stratum--grain" aria-label={TEXTS.region} data-testid="site-bar" data-origin={s.origin} data-connected={a ? 'yes' : 'no'} data-open={open ?? undefined}>
      {props.icon && <Duotone />}
      <div class="site-bar__row">
        <p class="site-bar__site">
          <SiteIcon src={props.icon} parts={s.parts} onError={on.iconFailed} />
          <Host parts={s.parts} host={s.host} fit={props.fit ?? WHOLE} />
          {a && (
            <>
              <span class="site-bar__mark" aria-hidden="true" data-testid="site-bar-mark" />
              <span class="sr-only">{TEXTS.connected}</span>
            </>
          )}
        </p>
        {a ? (
          <span class="site-bar__tools">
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
          </span>
        ) : (
          <button
            type="button"
            class="site-bar__connect"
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
          {open === 'details' ? a && <AccountLine a={a} onChoose={on.switchAccount} /> : props.flow && <FlowPanel step={open} flow={props.flow} owner={props.owner} on={on} />}
        </div>
      )}
    </section>
  )
}

/** Fills `el` with the host's words as Host draws them: `sub`, a break, then `domain`, on one line
 * where `line`. */
function fillHost(el: HTMLElement, sub: string, domain: string, line: boolean) {
  const span = (cls: string, text: string) => {
    const s = document.createElement('span')
    s.className = cls
    text.split(/(?<=\.)/).forEach((p, i) => {
      if (i) s.append(document.createElement('wbr'))
      s.append(p)
    })
    return s
  }
  el.replaceChildren(...(sub ? [span('site-bar__sub', sub), document.createElement('wbr')] : []), span(line ? 'site-bar__domain site-bar__domain--line' : 'site-bar__domain', domain))
}

/** How the host `parts` fits beside the icon and the mark in its row (`host`, the bar's host as it
 * shows), measured with the browser's own layout in a hidden copy of the host at the room's width:
 * whether the registrable domain fits one line, then how much of the subdomains to cut so the host
 * takes two lines at most (cutSub). Where nothing is laid out (a DOM in a test), the host whole. */
export function measureHost(host: HTMLElement, parts: HostParts): HostFit {
  const site = host.closest<HTMLElement>('.site-bar__site')
  const item = host.closest<HTMLElement>('.site-bar__term') ?? host
  if (!site) return WHOLE
  const gap = parseFloat(getComputedStyle(site).columnGap) || 0
  let room = site.clientWidth
  for (const el of Array.from(site.children)) if (el !== item && getComputedStyle(el).position !== 'absolute') room -= el.getBoundingClientRect().width + gap
  if (!(room > 0)) return WHOLE
  const probe = document.createElement('span')
  probe.className = 'site-bar__host'
  probe.setAttribute('aria-hidden', 'true')
  probe.style.cssText = 'position: absolute; top: 0; left: 0; visibility: hidden; width: max-content'
  site.append(probe)
  try {
    const lh = parseFloat(getComputedStyle(probe).lineHeight)
    fillHost(probe, '', parts.domain, false)
    const line = probe.getBoundingClientRect().width <= room
    probe.style.width = `${room}px`
    const fits = (sub: string) => {
      fillHost(probe, sub, parts.domain, line)
      return !(lh > 0) || Math.round(probe.getBoundingClientRect().height / lh) <= 2
    }
    return { cut: cutSub(parts.sub, fits), line }
  } finally {
    probe.remove()
  }
}

/** The network a step stands on for `pick`: `want` where the account is on it, else its first. */
export const chainFor = (pick: BarChoice | undefined, want: number | null | undefined): number | null => (pick ? (want && pick.chains.includes(want) ? want : pick.chains[0]) : null)

/** How the host of `origin` fits its row (measureHost), kept current: measured after each render,
 * before it paints, as the panel's width changes and once the fonts are in. `find` gives the host's
 * element as it shows (Host, data-testid="site-bar-host"). */
export function useHostFit(find: () => HTMLElement | null, origin: string | null, suffixes: Suffixes | null): HostFit {
  const [fit, setFit] = useState<HostFit>(WHOLE)
  const measure = useRef(() => {})
  measure.current = () => {
    const host = find()
    const next = host && origin ? measureHost(host, hostParts(origin, suffixes)) : WHOLE
    setFit((f) => (f.cut === next.cut && f.line === next.line ? f : next))
  }
  useLayoutEffect(() => measure.current())
  useEffect(() => {
    let live = true
    const again = () => live && measure.current()
    addEventListener('resize', again)
    document.fonts?.ready.then(again, () => {})
    return () => {
      live = false
      removeEventListener('resize', again)
    }
  }, [])
  return fit
}

/** The favicon of the site at `origin` asking (SiteHead), from the browser too: the active tab's
 * where that tab shows the site, else Chrome's favicon cache for the origin; null where there is
 * neither. */
export const askIcon = (origin: string): string | null => (activeSite() === origin ? activeIcon() : cachedIcon(origin))

/** A site as the bar's row shows it, its icon and its host, cut the same way where it is long: on
 * top of a site's own request to connect (screens/dapp-ask.tsx), `origin` the request's, the
 * browser's word for the page that asked; the letter disc where there is no icon or it doesn't
 * load. */
export function SiteHead(props: { origin: string }) {
  const [, setN] = useState(0)
  const [suffixes, setSuffixes] = useState(suffixesNow)
  const [broken, setBroken] = useState<string | null>(null)
  useEffect(() => {
    const stop = watchActiveSite(() => setN((n) => n + 1))
    loadSuffixes().then(setSuffixes, () => {})
    return () => void stop()
  }, [])
  const box = useRef<HTMLParagraphElement>(null)
  const fit = useHostFit(() => box.current?.querySelector<HTMLElement>('[data-testid="site-bar-host"]') ?? null, props.origin, suffixes)
  const parts = hostParts(props.origin, suffixes)
  const src = askIcon(props.origin)
  const icon = src && src !== broken ? src : null
  return (
    <>
      {icon && <Duotone />}
      <p class="site-bar__site" ref={box} data-testid="site-head">
        <SiteIcon src={icon} parts={parts} onError={() => setBroken(src)} />
        <Host parts={parts} host={hostOf(props.origin)} fit={fit} />
      </p>
    </>
  )
}

/** The bar as the screen places it (ui.tsx, SiteSlot), kept current: the active tab's site and
 * icon, the connected sites, the screen and the account chosen, and how the host fits its row,
 * measured after each render, as the panel's width changes and once the fonts are in. With no site
 * in the active tab, only the live region that says a site was connected or disconnected. */
export function SiteBar() {
  const app = useApp()
  const slot = useContext(SiteSlot)
  const names = useSafeNames()
  const [origin, setOrigin] = useState(activeSite)
  const [favicon, setFavicon] = useState(activeIcon)
  const [broken, setBroken] = useState<string | null>(null)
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
  // the host's fit, after each render, before it paints
  const fit = useHostFit(() => document.querySelector<HTMLElement>('[data-testid="site-bar"] [data-testid="site-bar-host"]'), origin, suffixes)
  // a step shown: its title takes focus; Escape, or a tap outside the bar, closes the panel
  const shown = open !== null && open !== 'details' && !!flow?.choices
  useEffect(() => {
    if (open === null) return
    if (shown) focusStep()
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

  const owner = app.safeAccount ? getAddress(app.safeAccount.owner) : null
  const told = (
    <span class="sr-only" aria-live="polite">
      {said}
    </span>
  )
  if (!slot || !owner || !origin || !list || !siteBarShown(hash)) return told
  const onScreen = accountOnScreen(hash, chosen)
  const connected = list.find((x) => x.origin === origin)
  const account = connected ? barAccount(connected, owner, names(connected.chain, connected.safe)) : null
  const s = barSite(origin, account, suffixes)

  /** Opens the steps on the account and network `from` names, where the member has them. */
  function startFlow(from: Chosen | null) {
    setOpen('wallet')
    setFlow({ choices: null, pick: null, chain: null, busy: false, error: null })
    firstFlow(app.env.db, owner!, from).then(setFlow, (e) => setFlow((f) => f && { ...f, error: e instanceof Error ? e.message : String(e) }))
  }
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
    next: () => setOpen((o) => (o === null || o === 'details' ? o : stepAfter(o, choiceOf(flow, flow?.pick ?? null)))),
    back: () => {
      setFlow((f) => f && { ...f, error: null })
      setOpen((o) => (o === null || o === 'details' ? o : stepBefore(o, choiceOf(flow, flow?.pick ?? null))))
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
      <SiteBarView site={s} icon={favicon && favicon !== broken ? favicon : null} open={open} flow={flow} owner={owner} on={on} fit={fit} />
      {told}
    </>
  )
}
