// Small shared pieces of the screens.

import { type ComponentChildren, createContext } from 'preact'
import { useContext, useEffect, useId, useLayoutEffect, useRef, useState } from 'preact/hooks'
import qrcode from 'qrcode-generator'
import { type Address, type Hex, getAddress, isAddress, keccak256 } from 'viem'
import { FeedbackDialog, buildEnv, buildLine, buildShort, versionLabel } from './feedback'
import { COPY_TEXTS, explorerUrl, switcherShown } from './lib/account-menu'
import { type Rounding, amountAttrs, exactUnits, feeUnits, outUnits, roundUnits } from './lib/amounts'
import { short } from './lib/chain'
import { barOrder, namesOf, shownAs, shownName } from './lib/account-networks'
import { netMarkOf } from './lib/chains'
import { networkLogo } from './lib/site-chains'
import { addressGroups } from './lib/recipient-book'
import type { HoldLook } from './lib/send-hold'
import { passkey } from './lib/passkey'
import { lock, vaultView, watchVault } from './lib/vault'
import icons from '../../design/icons.svg'
import { CUE, picture } from '../../design/visuals/addr-pic.js'

export function go(path: string) {
  location.hash = path
}

/** What the app puts in each screen's bar, in its row: the Safe switcher once the browser has an
 * owner (Screen). */
export const HeaderExtra = createContext<ComponentChildren>(null)

/** What the app puts in each screen's bar, under its row: a site's request waiting, and the
 * requests refused. Never in the row, also where the switcher takes the title's place. */
export const HeaderAlerts = createContext<ComponentChildren>(null)

/** What the app lays over each screen from its bar's row, as the switcher lays its menu: a site's
 * request in the flat wallet (BarSheet; screens/flat-sites.tsx). */
export const HeaderSheet = createContext<ComponentChildren>(null)

/** What the app puts in each screen's bar, directly over the back control and the title, or on an
 * account's home, which has none, under the site bar: the flat wallet's submitting strip
 * (screens/submit-strip.tsx; design/components.css, 60). */
export const HeaderStrip = createContext<ComponentChildren>(null)

/** What a layer opened from the screen bar's `row` covers, made inert until the returned undo, so
 * neither focus nor a screen reader's cursor reaches it: the rest of the bar under the row (the
 * head, a note) and the screen under the bar (the site bar, the body); with `own`, the layer's own
 * elements in the row, the row's other parts too (the switcher, the bar's menu). What was inert
 * already stays so. The switcher's menu (screens/switcher.tsx) and BarSheet. */
export function coverUnder(row: Element, own?: Element[]): () => void {
  const bar = row.parentElement
  const screen = bar?.parentElement
  if (!bar || !screen) return () => {}
  const parts = [...bar.children, ...screen.children, ...(own ? row.children : [])]
  const covered = parts.filter((el): el is HTMLElement => el !== row && el !== bar && !own?.includes(el) && !(el as HTMLElement).inert)
  for (const el of covered) el.inert = true
  return () => {
    for (const el of covered) el.inert = false
  }
}

/** A sheet over the screen from the screen bar's row (HeaderSheet), as the switcher's menu opens
 * (design/components.css, 27 and 57): the screen under the row dimmed under the menu's scrim, the
 * sheet over it as wide as the bar, its body scrolling where it is taller than the room. Everything
 * but the sheet is inert while it is open, the row's own parts too (coverUnder), so the only ways
 * out are the sheet's own. A dialog named `label`: focus moves into it as it opens, where nothing
 * in it took focus, and goes back where it was once it closes. Escape calls `onEscape`; a tap on
 * the scrim reaches nothing and closes nothing. `at`: what it shows, its body back at its top when
 * that changes. */
export function BarSheet(props: { label: string; onEscape: () => void; at?: string; testid?: string; full?: boolean; children: ComponentChildren }) {
  const scrim = useRef<HTMLDivElement>(null)
  const sheet = useRef<HTMLDivElement>(null)
  const body = useRef<HTMLDivElement>(null)
  const escape = useRef(props.onEscape)
  escape.current = props.onEscape
  // what had focus before the sheet, read as it first renders: a part of it may take focus first
  const [before] = useState(() => document.activeElement as HTMLElement | null)
  useEffect(() => {
    const el = sheet.current!
    const row = el.closest('.screen-bar__row')
    const uncover = row ? coverUnder(row, [el, scrim.current!]) : () => {}
    if (!el.contains(document.activeElement)) el.focus()
    const key = (e: KeyboardEvent) => {
      if (e.key !== 'Escape') return
      e.preventDefault()
      escape.current()
    }
    addEventListener('keydown', key)
    return () => {
      removeEventListener('keydown', key)
      uncover()
      before?.focus?.()
    }
  }, [])
  useEffect(() => {
    if (sheet.current) {
      sheet.current.scrollTop = 0
      if (!sheet.current.contains(document.activeElement)) sheet.current.focus()
    }
    if (body.current) body.current.scrollTop = 0
  }, [props.at])
  return (
    <>
      <div ref={scrim} class="bar-sheet__scrim" aria-hidden="true" data-testid="bar-sheet-scrim" hidden={props.full} />
      <div ref={sheet} class={`bar-sheet${props.full ? ' bar-sheet--full' : ''}`} role="dialog" aria-modal="true" aria-label={props.label} tabIndex={-1} data-testid={props.testid}>
        <div ref={body} class="bar-sheet__body">
          {props.children}
        </div>
      </div>
    </>
  )
}

/** What the app puts under the screen bar of an account's home, once the browser has an owner: the
 * connected site bar (`bar`, pinned with the screen bar) and optional content below it (`below`,
 * such as the last transfer's result, which scrolls with Home). */
export const SiteSlot = createContext<{ bar: ComponentChildren; below?: ComponentChildren } | null>(null)

/** Whether a screen shows the site bar (SiteSlot): an account's home (`home`) alone, where there is
 * one; every other screen shows none (design/components.css, 48). */
export const siteBarIn = (slot: object | null, home: boolean): boolean => !!slot && home

/** Whether the switcher stands in the bar's row, where the # mark stood (Screen). */
export const InBar = createContext(false)

/** The app's database, for the screen bar's menu (app.tsx): its Lock now, while unlocked. None
 * before the database opens. */
export const ScreenDb = createContext<IDBDatabase | null>(null)

/** The sprite of the design system's icons (design/icons.svg): `<use href={icon('state-yes')}>`. */
export const icon = (id: string) => `${icons}#${id}`

/** A state's glyph from the sprite, beside its word (design/README.md, "Icons"). */
export function Glyph(props: { id: 'state-yes' | 'state-part' | 'state-no' | 'state-unknown' }) {
  return (
    <svg class="state-mark__glyph" aria-hidden="true" focusable="false">
      <use href={icon(props.id)} />
    </svg>
  )
}

/** The chevron at the end of a row that opens, and the back control's (icons.svg: nav-next, nav-back). */
export function Chevron(props: { back?: boolean; class?: string }) {
  return (
    <svg class={props.class ?? 'list-row__chevron'} aria-hidden="true" focusable="false">
      <use href={icon(props.back ? 'nav-back' : 'nav-next')} />
    </svg>
  )
}

/** Where a flow of three or more screens stands (design/components.css, "Step bar"): its name for
 * screen readers, its steps' names, and the step at hand, `at` (the steps before it are done; `at`
 * past the last step: all done). */
export interface StepSpec {
  label: string
  steps: string[]
  at: number
}

/** The step bar, the last line of the screen's foot: a band a step, done amber with a check, the
 * step at hand hollow, to come plain and quiet, and the count beside them ("2 of 5"). No step's
 * name shows: the screen's heading names it. Every step's name is in the list for screen readers,
 * and the count is read as "Step 2 of 5". */
export function StepBar(props: StepSpec) {
  const n = props.steps.length
  const now = Math.min(props.at, n - 1)
  return (
    <div class="step-bar" data-testid="step-bar" data-at={props.at}>
      <ol class="step-bar__bands" aria-label={props.label}>
        {props.steps.map((s, i) => {
          const state = i < props.at ? 'done' : i === props.at ? 'now' : 'next'
          return (
            <li key={i} class="step-bar__band" data-state={state} aria-current={state === 'now' ? 'step' : undefined}>
              <span class="sr-only">
                {state === 'done' ? 'Done: ' : state === 'next' ? 'Next: ' : ''}
                {s}
              </span>
            </li>
          )
        })}
      </ol>
      <p class="step-bar__count">
        <span class="sr-only">Step </span>
        {now + 1} of {n}
      </p>
    </div>
  )
}

/** Where a screen's step bar comes from when a part inside it decides the steps (useSteps). */
const StepSlot = createContext<((s: StepSpec | null) => void) | null>(null)

/** The step bar of the screen this part is in, set from the part: for a step whose steps depend on
 * what it has read. Gone when the part goes. */
export function useSteps(spec: StepSpec | null, deps: unknown[]) {
  const set = useContext(StepSlot)
  useEffect(() => {
    set?.(spec)
  }, deps)
  useEffect(() => () => set?.(null), [])
}

/** The screen's step bar for its foot, and how a foot says it is there: while a ScreenFoot is, the
 * step bar is its last line and the screen draws no foot of its own. */
const FootSteps = createContext<{ steps: StepSpec | null; held(by: number): void } | null>(null)

/** The foot's element, on night with its grain, as the screen is. While it stands, its height is the
 * scroll padding at the bottom of what scrolls it, the page or a request's full sheet
 * (design/components.css, 28, --screen-foot-stuck), so what takes focus scrolls into view over it. */
export function FootBox(props: { children: ComponentChildren; testid?: string; class?: string; data?: Record<string, string | undefined> }) {
  const ref = useRef<HTMLDivElement>(null)
  useLayoutEffect(() => {
    const el = ref.current
    if (!el || typeof ResizeObserver === 'undefined') return
    const scroller = el.closest<HTMLElement>('.bar-sheet') ?? document.documentElement
    // not while it is hidden (a screen kept under a site's request), as the bar (stuckPadding)
    const watch = new ResizeObserver(() => el.offsetHeight && scroller.style.setProperty('--screen-foot-stuck', `${el.offsetHeight}px`))
    watch.observe(el)
    return () => {
      watch.disconnect()
      scroller.style.removeProperty('--screen-foot-stuck')
    }
  }, [])
  const data = Object.fromEntries(Object.entries(props.data ?? {}).map(([k, v]) => [`data-${k}`, v]))
  return (
    <div ref={ref} class={`screen-foot stratum--night stratum--grain${props.class ? ` ${props.class}` : ''}`} data-testid={props.testid} {...data}>
      {props.children}
    </div>
  )
}

/** A screen's last call, its body's last child: at the panel's foot on a short screen, pinned there
 * while a long one scrolls under it (design/components.css, "The screen's foot"). The screen's step
 * bar, if it has one, is its last line, under the buttons. */
export function ScreenFoot(props: { children: ComponentChildren; testid?: string }) {
  const foot = useContext(FootSteps)
  useLayoutEffect(() => {
    foot?.held(1)
    return () => foot?.held(-1)
  }, [])
  return (
    <FootBox testid={props.testid}>
      {props.children}
      {foot?.steps && <StepBar {...foot.steps} />}
    </FootBox>
  )
}

/** A screen: the sticky screen bar, then the body, all on the panel's night (app.tsx); the bar and a
 * foot, which stay in view while the body scrolls under them, carry the night and its grain
 * themselves. Where the switcher shows (HeaderExtra; lib/account-menu.ts, switcherShown), the bar
 * is the switcher and the bar's menu on every screen, as on the home, and the back control and the
 * title stand under its row, in the screen's head, the bar's last part, so they stay on top with it
 * while the screen scrolls (design/components.css, 9); elsewhere (no switcher, a token's page, a
 * Safe's check, a site's request) the bar is the mark or a back control, the title and the bar's
 * menu. While the bar sticks, the page's scroll padding at the top is its height, its head's
 * included (stuckPadding), so what takes focus scrolls into view under it. A flow's step bar is the
 * last line of the body's ScreenFoot, or, on a screen without one, the screen's own foot, the step
 * bar alone. On the account's home alone, the site bar (SiteSlot) under the screen bar, before the
 * body, scrolling away under the bar. What the app lays over the screen (HeaderSheet) hangs from
 * the bar's row, as the switcher's menu does. `switcher`: the account's home, with no head: its title is
 * there for screen readers only. `menu`: the bar's menu's first section, the account's (an
 * account's home only). `data`: data-* attributes for the screen's element, as tests read them. */
/** `onBack`: Back within the screen's own steps, which have no route of their own. */
export function Screen(props: { title: string; back?: string; onBack?: () => void; children: ComponentChildren; testid?: string; switcher?: boolean; menu?: MenuSection; steps?: StepSpec | null; data?: Record<string, string> }) {
  const extra = useContext(HeaderExtra)
  const alerts = useContext(HeaderAlerts)
  const sheet = useContext(HeaderSheet)
  const strip = useContext(HeaderStrip)
  const site = useContext(SiteSlot)
  const inBar = !!extra && (!!props.switcher || switcherShown(location.hash))
  /** the back control and the title under the bar's row: wherever the switcher is in it, but the home */
  const head = inBar && !props.switcher
  const [nested, setNested] = useState<StepSpec | null>(null)
  const steps = props.steps ?? nested
  /** the ScreenFoots in the body, which then hold the step bar */
  const [feet, setFeet] = useState(0)
  const siteIn = siteBarIn(site, !!props.switcher)
  const data = Object.fromEntries(Object.entries(props.data ?? {}).map(([k, v]) => [`data-${k}`, v]))
  const bar = useRef<HTMLDivElement>(null)
  useEffect(() => {
    const el = bar.current
    if (!el || typeof ResizeObserver === 'undefined') return
    const keep = () => {
      const pad = stuckPadding(el, getComputedStyle(el).position)
      if (pad !== null) document.documentElement.style.setProperty('--screen-bar-stuck', pad)
    }
    keep()
    const watch = new ResizeObserver(keep)
    watch.observe(el)
    return () => watch.disconnect()
  }, [])
  const onBack = props.onBack
  const back = (props.back !== undefined || onBack) && (
    <a class="screen-bar__back" href={`#${props.back ?? '/'}`} aria-label="Back" onClick={onBack && ((e: MouseEvent) => (e.preventDefault(), onBack()))}>
      <Chevron back class="screen-bar__icon" />
    </a>
  )
  const title = (
    <div class="screen-bar__heading">
      <h1 class="screen-bar__title">{props.title}</h1>
    </div>
  )
  return (
    <StepSlot.Provider value={setNested}>
    <FootSteps.Provider value={{ steps, held: (by) => setFeet((n) => n + by) }}>
    <main class="screen" data-testid={props.testid} {...data}>
      <div ref={bar} class="screen-bar screen-bar--sticky stratum--night stratum--grain">
        {/* the back control and the title are in the row: the strip over it */}
        {!inBar && strip}
        <header class="screen-bar__row">
          {/* in the bar the switcher puts the account's picture in the mark's place */}
          {!head && (back || (!inBar && <Mark />))}
          {inBar ? (
            <>
              {!head && <h1 class="sr-only">{props.title}</h1>}
              <InBar.Provider value={true}>{extra}</InBar.Provider>
            </>
          ) : (
            title
          )}
          <BarMenu section={props.menu} />
          {/* over the screen from the row, as the switcher's menu (BarSheet) */}
          {sheet}
        </header>
        {alerts}
        {head && strip}
        {head && (
          <div class="screen-head" data-testid="screen-head">
            {back}
            {title}
          </div>
        )}
        {siteIn && site!.bar}
        {props.switcher && inBar && strip}
      </div>
      {siteIn && site!.below}
      <div class="body">
        {props.children}
        {steps && feet === 0 && (
          <FootBox testid="step-foot">
            <StepBar {...steps} />
          </FootBox>
        )}
      </div>
    </main>
    </FootSteps.Provider>
    </StepSlot.Provider>
  )
}

/** The page's scroll padding at the top for a screen's sticky `bar` (design/components.css, 9,
 * --screen-bar-stuck), from its height and its computed `position`: the height while it sticks, 0
 * while it scrolls away (a note in it); null while it is hidden (a screen kept under a site's
 * request), so the screen shown keeps its own. */
export function stuckPadding(bar: { offsetHeight: number }, position: string): string | null {
  if (bar.offsetHeight === 0) return null
  return position === 'sticky' ? `${bar.offsetHeight}px` : '0px'
}

/** The screen bar's menu's words, in one place for the wording read: the app's actions, then the
 * account's section on its home (homeSection). */
export const BAR_TEXTS = {
  menu: 'Menu',
  settings: 'Settings',
  security: 'Security',
  lock: 'Lock now',
  feedback: 'Feedback',
  thisSafe: 'This Safe',
  thisWallet: 'This wallet',
  owners: 'Signers and threshold',
  details: 'Details',
  sites: 'Connected sites',
  safeApp: 'Open in Safe’s app',
}

/** The account's section of the bar's menu on its home, its label and its actions in order: a team
 * Safe's, "This Safe", Signers and threshold where the member's Winterlock signer is one of its
 * signers, Details, Connected sites, Safe's app where `safeApp` (a network it serves, the Safe
 * created), and Exposure check (Max, Q401); the member's own wallet's, "This wallet", Details, then Connected sites. */
export function homeSection(p: { wallet: boolean; member: boolean; safeApp: boolean }): { label: string; actions: ('owners' | 'details' | 'sites' | 'safe-app' | 'exposure')[] } {
  if (p.wallet) return { label: BAR_TEXTS.thisWallet, actions: ['details', 'sites'] }
  return { label: BAR_TEXTS.thisSafe, actions: [...(p.member ? (['owners'] as const) : []), 'details', 'sites', ...(p.safeApp ? (['safe-app'] as const) : []), 'exposure'] }
}

/** What the screen bar's menu holds, in order: Settings and, while there is a key to lock, Security
 * (screens/security.tsx) and Lock now (what Security's "Lock now" does), but not over a site's
 * request, which decides for one Safe as the switcher does; and Feedback, everywhere. */
export function barActions(p: { unlocked: boolean; request: boolean }): ('settings' | 'security' | 'lock' | 'feedback')[] {
  if (p.request) return ['feedback']
  return p.unlocked ? ['settings', 'security', 'lock', 'feedback'] : ['settings', 'feedback']
}

/** The screen bar's menu, at the bar's right on every screen (design/components.css, "Menus"):
 * on an account's home its `section` first, then Settings, Security, Lock now and Feedback, which keeps its
 * dialog, and at its foot the extension's version, which copies the build's line and keeps the menu
 * open; "Copied" is said beside the menu, so it is still said once the menu closes. Its control is
 * two bars, one over the other (nav-menu-2). */
function BarMenu(props: { section?: MenuSection }) {
  const db = useContext(ScreenDb)
  const [open, setOpen] = useState(false)
  const dialog = useRef<HTMLDialogElement>(null)
  const version = useVersion()
  const actions: Record<ReturnType<typeof barActions>[number], MenuAction> = {
    settings: { label: BAR_TEXTS.settings, href: '#/settings', current: location.hash.startsWith('#/settings'), testid: 'menu-settings' },
    security: { label: BAR_TEXTS.security, href: '#/security', current: location.hash.startsWith('#/security'), testid: 'menu-security' },
    lock: { label: BAR_TEXTS.lock, run: () => db && lock(db), testid: 'menu-lock' },
    feedback: { label: BAR_TEXTS.feedback, run: () => dialog.current?.showModal(), testid: 'feedback' },
  }
  const shown = barActions({ unlocked: !!db && vaultView(db).status === 'unlocked', request: location.hash === '#/dapp' })
  return (
    <span class="menu-anchor">
      <Menu label={BAR_TEXTS.menu} icon="nav-menu-2" open={open} onOpen={setOpen} section={props.section} actions={shown.map((k) => actions[k])} foot={<VersionButton menu {...version} />} testid="bar-menu" buttonTestid="bar-menu-button" />
      <span class="sr-only" aria-live="polite">
        {version.done ? COPY_TEXTS.copied : ''}
      </span>
      <FeedbackDialog dialog={dialog} />
    </span>
  )
}

/** The build's whole line (feedback.tsx, buildLine), and its copy with the done state (useCopy). */
function useVersion() {
  const line = buildLine(buildEnv())
  const [done, copy] = useCopy(line)
  return { line, done, copy }
}

/** The extension's version (design/components.css, "The version line"): a button that copies the
 * build's whole `line`, named for it ("Copy the version: Winterlock 0.4.0 (…)"), its words "Copied"
 * while `done`. `menu`: the bar's menu's foot, a menu item showing the whole line; else the
 * welcome's, the short form alone ("v0.4.0 · testnet"). */
export function VersionButton(props: { line: string; done: boolean; copy: () => void; menu?: boolean }) {
  return (
    <button
      type="button"
      class={`${props.menu ? 'menu__item menu__version' : 'version-line'}${props.done ? ' is-done' : ''}`}
      role={props.menu ? 'menuitem' : undefined}
      tabIndex={props.menu ? -1 : undefined}
      aria-label={versionLabel(props.line)}
      data-testid={props.menu ? 'menu-version' : 'welcome-version'}
      onClick={props.copy}
    >
      <span class="btn__labels">
        <span data-s="rest">{props.menu ? props.line : buildShort(buildEnv())}</span>
        <span data-s="done">{COPY_TEXTS.copied}</span>
      </span>
    </button>
  )
}

/** The welcome's version, at its foot (VersionButton), with the live region that says "Copied". */
export function VersionLine() {
  const version = useVersion()
  return (
    <>
      <VersionButton {...version} />
      <span class="sr-only" aria-live="polite">
        {version.done ? COPY_TEXTS.copied : ''}
      </span>
    </>
  )
}

/** An action of a menu (Menu): a link, `href` (`external`: in a new tab, with no referrer and no
 * opener, the new tab's mark after its words and "(opens in a new tab)" for a screen reader;
 * `current`: the screen shown), or a button, `run`. Chosen, the menu closes and focus goes back to
 * its button, unless the action `moves` it on (as Rename, to its field). */
export interface MenuAction {
  label: string
  href?: string
  external?: boolean
  current?: boolean
  run?: () => void
  moves?: boolean
  /** after its words, at the item's end */
  aside?: ComponentChildren
  testid?: string
}

/** A section of a menu, above its other actions and ruled off from them: a group named by its
 * label, which shows over its actions and isn't read twice (design/components.css, "Menus"). */
export interface MenuSection {
  label: string
  actions: MenuAction[]
}

/** A menu that opens from its button (design/components.css, "Menus"): the button names it and says
 * whether it is open; open, focus is on its first action, the arrow keys, Home and End move it round
 * them, and Escape, Tab, a tap outside or a choice close it, focus back on the button but for Tab.
 * It follows its button in the page, so focus keeps its order. `head`: what stands above the
 * actions and is none of them (a Safe's whole address); `section`: actions in a group of their own
 * before the others, the menu then as wide as its longest action; `foot`: a menu item of its own
 * after them, under a rule, that doesn't close the menu (the bar's version); `inline`: it opens in
 * place under its row rather than hanging from its button. */
export function Menu(props: { label: string; icon: 'nav-menu-2' | 'nav-more'; open: boolean; onOpen: (open: boolean) => void; actions: MenuAction[]; section?: MenuSection; foot?: ComponentChildren; head?: ComponentChildren; inline?: boolean; testid?: string; buttonTestid?: string; data?: Record<string, string> }) {
  const id = useId()
  const button = useRef<HTMLButtonElement>(null)
  const box = useRef<HTMLDivElement>(null)
  const items = () => [...(box.current?.querySelectorAll<HTMLElement>('[role="menuitem"]') ?? [])]
  useEffect(() => {
    if (!props.open) return
    items()[0]?.focus()
    const away = (e: PointerEvent) => {
      const t = e.target as Node | null
      if (t && !button.current?.contains(t) && !box.current?.contains(t)) props.onOpen(false)
    }
    document.addEventListener('pointerdown', away)
    return () => document.removeEventListener('pointerdown', away)
  }, [props.open])
  const close = (focus: boolean) => {
    props.onOpen(false)
    if (focus) button.current?.focus()
  }
  const keys = (e: KeyboardEvent) => {
    const all = items()
    const at = all.indexOf(document.activeElement as HTMLElement)
    const to = (i: number) => {
      e.preventDefault()
      all[(i + all.length) % all.length]?.focus()
    }
    if (e.key === 'Escape') {
      // this menu only, not the switcher it may stand in
      e.preventDefault()
      e.stopPropagation()
      close(true)
    } else if (e.key === 'ArrowDown') to(at + 1)
    else if (e.key === 'ArrowUp') to(at < 0 ? -1 : at - 1)
    else if (e.key === 'Home') to(0)
    else if (e.key === 'End') to(-1)
    else if (e.key === 'Tab') close(false)
  }
  const choose = (a: MenuAction) => {
    close(!a.moves)
    a.run?.()
  }
  const data = Object.fromEntries(Object.entries(props.data ?? {}).map(([k, v]) => [`data-${k}`, v]))
  const item = (a: MenuAction) => (
    <li role="none" key={a.label}>
      {a.href ? (
        <a class="menu__item" role="menuitem" tabIndex={-1} href={a.href} target={a.external ? '_blank' : undefined} rel={a.external ? 'noreferrer noopener' : undefined} aria-current={a.current ? 'page' : undefined} data-testid={a.testid} onClick={() => choose(a)}>
          {a.label}
          {a.aside}
          {a.external && (
            <>
              <svg class="menu__external" aria-hidden="true" focusable="false">
                <use href={icon('nav-external')} />
              </svg>
              <span class="sr-only"> (opens in a new tab)</span>
            </>
          )}
        </a>
      ) : (
        <button type="button" class="menu__item" role="menuitem" tabIndex={-1} data-testid={a.testid} onClick={() => choose(a)}>
          {a.label}
        </button>
      )}
    </li>
  )
  const section = props.section?.actions.length ? props.section : null
  return (
    <>
      <button
        ref={button}
        type="button"
        class="menu-button"
        aria-haspopup="menu"
        aria-expanded={props.open}
        aria-controls={props.open ? id : undefined}
        aria-label={props.label}
        title={props.label}
        data-testid={props.buttonTestid}
        {...data}
        onClick={() => props.onOpen(!props.open)}
        onKeyDown={(e) => {
          if (e.key === 'ArrowDown' && !props.open) {
            e.preventDefault()
            props.onOpen(true)
          } else if (e.key === 'Escape' && props.open) {
            e.stopPropagation()
            props.onOpen(false)
          }
        }}
      >
        <svg class="menu-button__icon" aria-hidden="true" focusable="false">
          <use href={icon(props.icon)} />
        </svg>
      </button>
      {props.open && (
        <div ref={box} class={props.inline ? 'menu menu--inline' : section ? 'menu menu--wide' : 'menu'} data-testid={props.testid} onKeyDown={keys}>
          {props.head && <div class="menu__head">{props.head}</div>}
          <ul class="menu__list" role="menu" id={id} aria-label={props.label}>
            {section && (
              <>
                <li role="none">
                  <ul class="menu__group" role="group" aria-label={section.label} data-testid="menu-section" data-label={section.label}>
                    <li role="presentation" class="menu__label" aria-hidden="true">
                      {section.label}
                    </li>
                    {section.actions.map(item)}
                  </ul>
                </li>
                <li role="separator" class="menu__rule" />
              </>
            )}
            {props.actions.map(item)}
            {props.foot && (
              <>
                <li role="separator" class="menu__rule" />
                <li role="none">{props.foot}</li>
              </>
            )}
          </ul>
        </div>
      )}
    </>
  )
}

/** A network's logo, round (design/network-logos/, lib/site-chains.ts, networkLogo), or a test
 * network's mark, as a test network has none (design/components.css, 43): decoration, the network's
 * name in its tip and in the words beside it or for a screen reader. 16 px in a line, `size` 24 in
 * a choice of networks; `class`: the badge's on a token's logo (.token-row__net, 49). The network
 * as the play page's stand-in shows it (lib/account-networks.ts, shownAs). None for a network with
 * neither. */
export function NetworkMark(props: { chain: number; size?: 16 | 24; class?: string }) {
  const shown = shownAs(props.chain)
  const name = shownName(props.chain)
  const more = props.class ? ` ${props.class}` : ''
  const src = networkLogo(shown)
  const size = props.size ?? 16
  if (src) return <img class={`net-logo${more}`} src={src} alt="" width={size} height={size} title={name} aria-hidden="true" data-testid="net-logo" data-chain={String(shown)} />
  const mark = netMarkOf(shown)
  if (!mark) return null
  return <span class={`net-mark net-mark--${mark}${more}`} aria-hidden="true" title={name} data-testid="net-mark" data-mark={mark} />
}

/** The networks an account is on, in their order, each logo a third over the one before
 * (design/components.css, 49, .net-marks): decoration, their names in its tip; the words for a
 * screen reader stand beside it. One network stands alone (NetworkMark). `firstOnTop` (a stack
 * beside an address, .net-marks--first-on-top; Max, Q301): in the account bar's order, Ethereum
 * first and on top, then Base, then Arbitrum One (barOrder), each logo a third under the one
 * before, its tip in that order. */
export function NetworkMarks(props: { chains: number[]; firstOnTop?: boolean }) {
  if (props.chains.length < 2) return props.chains.length ? <NetworkMark chain={props.chains[0]} /> : null
  const chains = props.firstOnTop ? barOrder(props.chains) : props.chains
  return (
    <span class={props.firstOnTop ? 'net-marks net-marks--first-on-top' : 'net-marks'} aria-hidden="true" title={namesOf(chains)} data-testid="net-marks" data-chains={chains.map(shownAs).join(' ')}>
      {chains.map((c) => (
        <NetworkMark key={c} chain={c} />
      ))}
    </span>
  )
}

/** The # mark (design/components.css, "The # mark"): two bars and the slanted strokes, one cell of light. */
export function Mark() {
  return (
    <svg class="screen-bar__mark" viewBox="0 0 32 32" aria-hidden="true" focusable="false">
      <path class="mark__ink" d="M1 8.5H31V12.5H1ZM1 19.5H31V23.5H1ZM11.82 2H16.02L14.3 7.2H10.1ZM7.93 13.8H12.13L10.67 18.2H6.47ZM4.3 24.8H8.5L6.78 30H2.58ZM21.22 2H25.42L23.7 7.2H19.5ZM13.7 24.8H17.9L16.18 30H11.98Z" />
      <path class="mark__light" d="M17.33 13.8H21.53L20.07 18.2H15.87Z" />
    </svg>
  )
}

/** A section of a screen: ruled above, a heading at the panel's size. A caution is a pending note,
 * a failure or a security warning a danger note, a success a protected one. */
export function Panel(props: { title?: ComponentChildren; children: ComponentChildren; tone?: 'warn' | 'danger' | 'ok' | 'plain'; testid?: string; class?: string }) {
  const note = { warn: ' note note--pending', danger: ' note note--danger', ok: ' note note--protected', plain: '' }[props.tone ?? 'plain']
  return (
    <section class={`panel${note}${props.class ? ` ${props.class}` : ''}`} data-testid={props.testid}>
      {props.title && <h2 class="panel__title">{props.title}</h2>}
      {props.children}
    </section>
  )
}

/** The most characters a poster figure shows at the poster size, --text-poster: its digits, group
 * commas and point, not its unit. Past them it takes the long size, --text-poster-long, so it stays
 * on one line in the 320 px side panel (design/components.css, "When the long size applies"). The
 * flat wallet's transfer form keeps this rule for an amount as typed (transfer-fields.tsx); the
 * other screens fit a figure by lib/poster-figure.ts. */
export const POSTER_CHARS = 6

/** The poster figure's classes for an amount as written ("1.42", "1,234.5"). */
export const posterFigureClass = (amount: string) => (amount.length > POSTER_CHARS ? 'poster__figure poster__figure--long' : 'poster__figure')

/** The classes of what a transaction does and to whom (design/components.css, "A transaction's
 * summary"): `lead`, the summary at the top of a signing screen, on dusk from edge to edge; any
 * other, a summary in a list or nested in another, plain. */
export const summaryClass = (lead?: boolean) => (lead ? 'tx-summary tx-summary--lead stratum stratum--dusk stratum--panel stratum--flush stratum--bleed' : 'tx-summary')

export { COPY_TEXTS }

/** Copies `text`; true for 1.6 s after it worked (the button's done state), and `onCopied` told. */
export function useCopy(text: string, onCopied?: () => void): [boolean, () => Promise<void>] {
  const [done, setDone] = useState(false)
  const copy = async () => {
    try {
      await navigator.clipboard.writeText(text)
      setDone(true)
      onCopied?.()
      setTimeout(() => setDone(false), 1600)
    } catch {
      /* no clipboard: the text is selectable */
    }
  }
  return [done, copy]
}

/** A copy-icon button's markup, shared across screens that copy with an icon (`CopyIconButton`,
 * `CopyAddress`): static `aria-label` (so `"Copied"` is announced once, in the single polite live
 * region), optional `children` before the icon, and the caller's `class` and `iconClass`. */
export function CopyIcon(props: {
  text: string
  done: boolean
  copy: () => void
  class: string
  iconClass: string
  testid?: string
  label?: string
  ariaLabel?: string
  children?: ComponentChildren
}) {
  const label = props.label ?? COPY_TEXTS.copy
  return (
    <>
      <button
        type="button"
        class={`${props.class}${props.done ? ' is-done' : ''}`}
        aria-label={props.ariaLabel ?? label}
        title={label}
        data-testid={props.testid}
        data-value={props.text}
        onClick={props.copy}
      >
        {props.children}
        <svg class={props.iconClass || undefined} aria-hidden="true" focusable="false">
          <use href={icon(props.done ? 'state-yes' : 'addr-copy')} />
        </svg>
      </button>
      <span class="sr-only" aria-live="polite">
        {props.done ? COPY_TEXTS.copied : ''}
      </span>
    </>
  )
}

/** A copy-icon button with its own `useCopy` state (`CopyIcon`), for callers that don't lift the
 * state out for hook-free tests. */
export function CopyIconButton(props: {
  text: string
  class: string
  iconClass: string
  testid?: string
  label?: string
  ariaLabel?: string
  children?: ComponentChildren
}) {
  const [done, copy] = useCopy(props.text)
  return <CopyIcon {...props} done={done} copy={copy} />
}

/** A Copy button with its done state, said in a polite live region. `primary`: the amber primary,
 * where copying is the screen's one action (Receive). */
export function CopyButton(props: { text: string; testid?: string; label?: string; primary?: boolean; onCopied?: () => void }) {
  const [done, copy] = useCopy(props.text, props.onCopied)
  return (
    <>
      <button type="button" class={`btn ${props.primary ? 'btn--primary' : 'btn--secondary'} addr__copy${done ? ' is-done' : ''}`} data-testid={props.testid} onClick={copy}>
        <span class="btn__labels">
          <span data-s="rest">{props.label ?? 'Copy'}</span>
          <span data-s="done">{COPY_TEXTS.copied}</span>
        </span>
      </button>
      <span class="sr-only" aria-live="polite">
        {done ? COPY_TEXTS.copied : ''}
      </span>
    </>
  )
}

/** An address whole, the one way a screen shows it where it has a line of its own (design/components.css,
 * 31, .addr-full; Max, 23 Dec), as Send's review shows a recipient: its picture, whose it is over it
 * (`label`, a role as "From"; `name`), the address in blocks, and the copy icon right beside them,
 * which copies it whole and checksummed. `children`: what belongs to it, under it. `picture` false:
 * only where its picture stands right beside or over it already. `hash`: the badge on the picture
 * and its words. `onCopied`: told once a copy worked. `copy` false: a button under it copies it. */
export function AddrFull(props: {
  value: string
  label?: ComponentChildren
  name?: ComponentChildren
  picture?: boolean
  hash?: boolean
  testid?: string
  copyTestid?: string
  copy?: false
  onCopied?: () => void
  children?: ComponentChildren
}) {
  const value = getAddress(props.value)
  const [done, copy] = useCopy(value, props.onCopied)
  const bare = props.picture === false
  const headed = !!props.label || !!props.name
  return (
    <div class={`addr-full${headed ? ' addr-full--headed' : ''}${bare ? ' addr-full--bare' : ''}`} data-address={value}>
      <div class="addr-full__row">
        {!bare && <AddrPic address={value} size={32} hash={props.hash} />}
        {headed && (
          <div class="addr-full__head">
            {props.label && <p class="addr-full__label">{props.label}</p>}
            {props.name && <div class="addr-full__name">{props.name}</div>}
          </div>
        )}
        <AddrBlocks value={value} testid={props.testid} whole />
        {props.hash && <span class="sr-only">, {HASH_WORDS}</span>}
        {props.copy !== false && <CopyIcon text={value} done={done} copy={copy} class="menu-button addr-copy" iconClass="menu-button__icon" testid={props.copyTestid ?? 'addr-copy'} />}
        {props.children && <div class="addr-full__note">{props.children}</div>}
      </div>
    </div>
  )
}

/** An address cut short with its copy icon, one button (design/components.css, 31, .addr-short-copy):
 * in a row, a bar or a list that isn't itself one tap target. It copies the whole address. */
export function AddrCopy(props: { value: string; testid?: string }) {
  const value = getAddress(props.value)
  return (
    <CopyIconButton text={value} class="addr-short-copy" iconClass="" ariaLabel={`${COPY_TEXTS.copy}: ${value.slice(0, 8)}…${value.slice(-6)}`} testid={props.testid ?? 'addr-copy'}>
      <ShortAddr value={value} />
    </CopyIconButton>
  )
}

/** A labelled address (AddrFull), or a hash cut short with its copy icon. */
export function Addr(props: { value: string; label?: ComponentChildren; testid?: string; full?: boolean; picture?: boolean; verifiedQuorum?: boolean; iconCopy?: boolean }) {
  const v = props.value
  if (isAddress(v, { strict: false })) return <AddrFull value={v} label={props.label} testid={props.testid} hash={props.verifiedQuorum} />
  return (
    <div class="addr">
      {props.label && <span class="addr__label">{props.label}</span>}
      <div class="addr__row">
        <span class="addr__value" data-testid={props.testid} data-value={v}>
          <ShortAddr value={v} />
        </span>
        <CopyIconButton text={v} class="menu-button addr-copy" iconClass="menu-button__icon" label="Copy" />
      </div>
    </div>
  )
}

/** A double- or triple-click on an address's blocks selects all of them, never the one block a
 * double-click takes (AddrBlocks' `whole`). */
export function selectWhole(e: MouseEvent) {
  if (e.detail < 2) return
  e.preventDefault()
  window.getSelection()?.selectAllChildren(e.currentTarget as Node)
}

/** A copy of a selection inside an address's blocks gives its characters alone: the blocks are a
 * grid's cells, between which a browser copies a line break (#329). A selection reaching past the
 * blocks copies as the browser copies it. */
export function copyBare(e: ClipboardEvent) {
  const blocks = e.currentTarget as Node
  const s = window.getSelection()
  const r = s && s.rangeCount ? s.getRangeAt(0) : null
  if (!r || !e.clipboardData || !blocks.contains(r.startContainer) || !blocks.contains(r.endContainer)) return
  e.clipboardData.setData('text/plain', r.toString())
  e.preventDefault()
}

/** An address whole, where the member acts on it (design/components.css, "Addresses"): DM Mono in
 * blocks of four, five a line, the first and last eight characters after 0x stressed. Its text is
 * the address itself, and a copy by hand gives its characters without line breaks (copyBare,
 * #329). `whole` (AddrFull, with the copy icon beside it): a double- or triple-click selects the
 * whole address (selectWhole); only the icon copies by itself. */
export function AddrBlocks(props: { value: string; testid?: string; whole?: boolean }) {
  const groups = addressGroups(props.value)
  return (
    <p
      class="addr-blocks"
      data-testid={props.testid}
      data-value={props.value}
      data-select={props.whole ? 'whole' : undefined}
      onMouseDown={props.whole ? selectWhole : undefined}
      onCopy={copyBare}
    >
      {groups.map((g, i) => (
        <span key={g.at} class={g.bold ? 'addr-blocks__group addr-blocks__group--end' : 'addr-blocks__group'}>
          {i === 0 && <span class="addr-blocks__prefix">0x</span>}
          {g.text}
        </span>
      ))}
    </p>
  )
}

/** A name over its address, never in its place: an ENS name or the address book's. */
export function Named(props: { name: string; address: string; testid?: string }) {
  return (
    <span class="named" data-testid={props.testid} data-address={props.address}>
      <span class="named__name">{props.name}</span>
      <span class="named__addr">
        <ShortAddr value={props.address} />
      </span>
    </span>
  )
}

/** A word with its explanation in a tip (design/components.css, "Terms"; visuals/kit.js places it in
 * the panel): a dotted underline that opens one or two sentences on hover, focus or a tap, closed by
 * Escape. Its label is a button: never inside a link, a button or a summary. `class`: the label's
 * own classes beside term__label, as a state chip's, whose word the underline then runs under.
 * `links`: links at the tip's end, on a line of their own (.term__links); the tip stays open while
 * focus is in it, so Tab goes from the label to them, and a tap on one follows it. A tip with links
 * is no tooltip, which holds text only. */
export function Term(props: { tip: ComponentChildren; links?: ComponentChildren; children: ComponentChildren; testid?: string; class?: string }) {
  const id = useId()
  return (
    <span class="term" data-testid={props.testid}>
      <button type="button" class={props.class ? `term__label ${props.class}` : 'term__label'} aria-describedby={id}>
        {props.children}
      </button>
      <span class="term__tip" role={props.links ? undefined : 'tooltip'} id={id}>
        {props.tip}
        {props.links && <span class="term__links">{props.links}</span>}
      </span>
    </span>
  )
}

/** The round actions' icons (design/icons.svg), in one place: Send's up arrow, Receive's down
 * arrow, and for Activity the angle brackets that mark a call in Activity's rows. */
export const ACTION_ICONS = { send: 'action-send', receive: 'action-receive', activity: 'activity-call' } as const

/** A round action of an account's home (design/components.css, "Wallet home"): its disc and icon
 * (ACTION_ICONS) over its word, on the night: the primary's disc amber, another's an outline. A link
 * with `href`, else a button. */
export function RoundAction(props: { icon: keyof typeof ACTION_ICONS; label: string; href?: string; onClick?: () => void; primary?: boolean; disabled?: boolean; testid?: string }) {
  const cls = props.primary ? 'wallet-action wallet-action--primary' : 'wallet-action'
  const inner = (
    <>
      <span class="wallet-action__disc">
        <svg class="wallet-action__icon" aria-hidden="true" focusable="false">
          <use href={icon(ACTION_ICONS[props.icon])} />
        </svg>
      </span>
      {props.label}
    </>
  )
  return props.href && !props.disabled ? (
    <a class={cls} href={props.href} data-testid={props.testid}>
      {inner}
    </a>
  ) : (
    <button type="button" class={cls} data-testid={props.testid} disabled={props.disabled} onClick={props.onClick}>
      {inner}
    </button>
  )
}

/** The turning # mark (V-42, design/visuals/turn.js, which src/main.tsx loads), mounted once its box
 * is in the page; `class`: the box's own classes beside hero-mark, which give its size and place. */
export function TurningMark(props: { class: string }) {
  const ref = useRef<HTMLDivElement>(null)
  useEffect(() => {
    const wlv = (window as unknown as { WLV?: { mountAll(root: Element): void } }).WLV
    const box = ref.current?.parentElement
    if (wlv && box) wlv.mountAll(box)
  }, [])
  return <div class={`hero-mark ${props.class}`} data-v="V-42" ref={ref} />
}

/** A setting on or off that takes effect at once (design/components.css, "Switch"). */
export function Switch(props: { checked: boolean; onChange: (on: boolean) => void; children: ComponentChildren; testid?: string }) {
  return (
    <label class="switch">
      <input class="switch__input" type="checkbox" role="switch" data-testid={props.testid} data-on={String(props.checked)} checked={props.checked} onChange={(e) => props.onChange((e.target as HTMLInputElement).checked)} />
      {props.children}
    </label>
  )
}

/** A QR code on the QR frame's white stage, in the frame's ink. `small`: the small stage, where the
 * code shares a step's screen with its words and button; `medium`: the middle stage, a step under
 * the full one, Receive's (design/components.css, "QR frame"). */
export function Qr(props: { text: string; alphanumeric?: boolean; label?: string; children?: ComponentChildren; small?: boolean; medium?: boolean }) {
  const q = qrcode(0, 'M')
  q.addData(props.text, props.alphanumeric ? 'Alphanumeric' : 'Byte')
  q.make()
  const n = q.getModuleCount()
  const cells: string[] = []
  for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) if (q.isDark(r, c)) cells.push(`M${c + 4} ${r + 4}h1v1h-1z`)
  return (
    <div class={props.small ? 'qr-frame qr-frame--small' : props.medium ? 'qr-frame qr-frame--medium' : 'qr-frame'}>
      <div class="qr-frame__inner">
        <div class="qr-frame__stage">
          <svg class="qr-frame__svg" viewBox={`0 0 ${n + 8} ${n + 8}`} role="img" aria-label={props.label ?? props.text} shape-rendering="crispEdges">
            <path d={cells.join('')} />
          </svg>
        </div>
        {props.children && <div class="qr-frame__aside">{props.children}</div>}
      </div>
    </div>
  )
}

export interface StepState {
  label: string
  done?: number
  total?: number
}

/** Signer bands while something works (V-36), or filling as it goes (V-39), with its words. */
export function Progress(props: { step: StepState | null; started?: number; onCancel?: () => void }) {
  const [, tick] = useState(0)
  useEffect(() => {
    const t = setInterval(() => tick((x) => x + 1), 500)
    return () => clearInterval(t)
  }, [])
  if (!props.step) return null
  const { label, done, total } = props.step
  const pct = total ? Math.round((100 * (done ?? 0)) / total) : undefined
  const secs = props.started ? Math.floor((Date.now() - props.started) / 1000) : undefined
  const lit = pct === undefined ? 0 : Math.round((pct / 100) * BANDS)
  return (
    <div class="progress" role="status" aria-live="polite" data-testid="progress">
      <p class="progress__line">
        <span class={`bands bands--small ${pct === undefined ? 'bands--loading' : 'bands--fill'}`} aria-hidden="true">
          {Array.from({ length: BANDS }, (_, i) => (
            <span key={i} class="band" data-state={i < lit ? 'signed' : undefined} />
          ))}
        </span>
        <span>
          {label}
          {pct !== undefined ? ` (${pct}%)` : '…'}
        </span>
        {secs !== undefined && secs > 1 && <span class="progress__secs t-muted t-small">{secs} s</span>}
      </p>
      {props.onCancel && (
        <div class="actions row">
          <button type="button" class="btn btn--secondary" data-testid="cancel" onClick={props.onCancel}>
            Cancel
          </button>
        </div>
      )}
    </div>
  )
}

/** How many bands a progress line has. */
const BANDS = 5

/** Runs an action with progress and an error line. The action gets an AbortSignal: cancel()
 * aborts it (a board then gets CANCEL). */
/** the steps running now (useAction), on any screen */
let running = 0

/** Whether the member is in the middle of something on the screen shown: a step running, or a field
 * the cursor is in or something is typed in. A site's request then waits under the bar rather than
 * taking the panel; else it opens by itself, and the screen is kept for afterwards (lib/dapp-ext.ts,
 * #90). */
export function panelBusy(): boolean {
  if (running > 0) return true
  if (typeof document === 'undefined') return false
  const typed = (e: Element) => e instanceof HTMLTextAreaElement || (e instanceof HTMLInputElement && !['checkbox', 'radio', 'hidden', 'button', 'submit', 'range', 'file', 'color'].includes(e.type))
  const at = document.activeElement
  if (at && (typed(at) || at instanceof HTMLSelectElement)) return true
  return [...document.querySelectorAll('main.screen input, main.screen textarea')].some((e) => typed(e) && (e as HTMLInputElement).value !== '' && (e as HTMLElement).offsetParent !== null)
}

export function useAction() {
  const [step, setStep] = useState<StepState | null>(null)
  const [error, setError] = useState<string | null>(null)
  const [busy, setBusy] = useState(false)
  const [started, setStarted] = useState<number | undefined>()
  const [ctl, setCtl] = useState<AbortController | null>(null)
  async function run<T>(f: (step: (label: string, p?: { done: number; total: number }) => void, signal: AbortSignal) => Promise<T>): Promise<T | undefined> {
    setError(null)
    setBusy(true)
    setStarted(Date.now())
    const c = new AbortController()
    setCtl(c)
    running++
    try {
      return await f((label, p) => setStep({ label, done: p?.done, total: p?.total }), c.signal)
    } catch (e) {
      setError(short(e))
      return undefined
    } finally {
      running--
      setBusy(false)
      setStep(null)
      setCtl(null)
    }
  }
  const cancel = () => ctl?.abort()
  return { step, error, busy, run, started, setError, cancel }
}

export function ErrorLine(props: { error: string | null }) {
  return props.error ? (
    <p class="error" role="alert" data-testid="error">
      {props.error}
    </p>
  ) : null
}

export function Explorer(props: { base: string; tx?: string; address?: string }) {
  const href = props.tx ? `${props.base}/tx/${props.tx}` : `${props.base}/address/${props.address}`
  const v = (props.tx ?? props.address)!
  return (
    <a href={href} target="_blank" rel="noreferrer noopener">
      <code>{`${v.slice(0, 10)}…${v.slice(-6)}`}</code>
    </a>
  )
}

/** A contract's address whole (AddrFull) with a link to its page on `chain`'s explorer under it, in a
 * new tab, the new tab's mark after it; the link's name says the whole address. No link on a chain
 * with no explorer. */
export function ExplorerAddr(props: { chain: number; address: Address; label?: string }) {
  const href = explorerUrl(props.chain, props.address)
  return (
    <AddrFull value={props.address} label={props.label}>
      {href && (
        <a href={href} target="_blank" rel="noreferrer noopener" aria-label={`${props.address} on the explorer (opens in a new tab)`} data-testid="explorer-addr">
          View on the explorer
          <svg class="menu__external" aria-hidden="true" focusable="false">
            <use href={icon('nav-external')} />
          </svg>
        </a>
      )}
    </AddrFull>
  )
}

/** How long "hold to continue" is held, in milliseconds: the design system's --duration-hold, which
 * the fill takes (design/tokens.css). */
export const HOLD_MS = 1500

/** The sentences #81 added here, in one place (wl-market reads them). */
export const TEXTS = {
  /** a hold button let go too early, a click say: its label until it is pressed again
   * (data-testid of the button, data-hint="yes") */
  holdHint: (seconds: string) => `Keep it pressed for ${seconds} seconds`,
  /** while the browser's passkey prompt is open (PasskeyButton) */
  asking: 'Waiting…',
}

/** Send's hold: let go early, a short hint in the button's words until the next press; for a
 * screen reader, the hold's length after its words. */
export const HOLD_TEXTS = { keep: 'Keep holding', about: 'Hold for about one second.' }

/**
 * A button that acts only after it is held down for HOLD_MS: for going on past a warning, where a
 * single click is too easy. Pointer or keyboard (Space or Enter held); letting go early cancels,
 * and the label then says how long to hold (#81). While held it carries .is-holding, and the light
 * fills it (design/components.css, "Hold to confirm"). Its label says what it does ("Hold to send
 * anyway"); `data-testid` is on the button.
 * With `look` (lib/send-hold.ts; components.css, "Hold to send"), it is held for the look's
 * length, its words stay while it is held, and amber fills it from its start behind the words;
 * let go early, the fill drains back and the words say "Keep holding" until the next press.
 * With `signs`, what it does signs or sends: where a passkey locks the wallet (lib/passkey.ts), one
 * press asks for the passkey in the hold's place (PasskeyButton).
 */
export function HoldButton(props: HoldProps & { signs?: boolean }) {
  const locked = usePasskeyLock()
  return props.signs && locked ? <PasskeyButton {...props} db={locked} /> : <Held {...props} />
}

/** An ordinary message's Sign: one press; where a passkey locks the wallet, the press asks for it
 * (PasskeyButton), as everything that signs does (Q388), with `asks` as its words, as long as the
 * waiting's, so the icon stays beside them. */
export function SignButton(props: { label: string; asks: string; onDone: () => void; disabled?: boolean; testid?: string }) {
  const locked = usePasskeyLock()
  if (locked) return <PasskeyButton {...props} label={props.asks} db={locked} />
  return (
    <button type="button" class="btn btn--primary" data-testid={props.testid} disabled={props.disabled} onClick={props.onDone}>
      {props.label}
    </button>
  )
}

/** The screen's database where a passkey locks it, else null; follows the lock, which Settings can
 * change, in another window of the extension too. */
function usePasskeyLock(): IDBDatabase | null {
  const db = useContext(ScreenDb)
  const [, again] = useState(0)
  useEffect(() => watchVault(() => again((n) => n + 1)), [])
  return db && vaultView(db).passkey ? db : null
}

type HoldProps = { label: string; onDone: () => void; disabled?: boolean; testid?: string; tone?: 'danger' | 'secondary'; look?: HoldLook }

const toneClass = (tone: HoldProps['tone']) => (tone === 'danger' ? 'btn--danger' : tone === 'secondary' ? 'btn--secondary' : 'btn--primary')

/** The hold's words for a press: "Hold to sign and send" is "Sign and send". */
export const pressLabel = (label: string) => label.replace(/^Hold to (.)/, (_, c: string) => c.toUpperCase())

/** Signing confirmed with the passkey: a press opens the browser's prompt, and `onDone` runs only
 * once the passkey that locks this wallet has answered, and as it stood at the press: what the
 * screen showed then is what was confirmed. A closed prompt leaves the button as it was; leaving the
 * screen closes the prompt, and nothing is signed. */
function PasskeyButton(props: HoldProps & { db: IDBDatabase }) {
  const [asking, setAsking] = useState(false)
  const [error, setError] = useState<string | null>(null)
  const prompt = useRef<AbortController | null>(null)
  const disabled = useRef(props.disabled)
  disabled.current = props.disabled
  useEffect(() => () => prompt.current?.abort(), [])
  async function press() {
    if (prompt.current) return
    const { onDone } = props
    const p = (prompt.current = new AbortController())
    setError(null)
    setAsking(true)
    try {
      if ((await passkey().confirm(props.db, p.signal)) && !p.signal.aborted && !disabled.current) onDone()
    } catch (e) {
      if (!p.signal.aborted) setError(short(e))
    } finally {
      prompt.current = null
      if (!p.signal.aborted) setAsking(false)
    }
  }
  return (
    <>
      <ErrorLine error={error} />
      <button type="button" class={`btn ${toneClass(props.tone)}`} data-testid={props.testid} data-confirm="passkey" aria-busy={asking} disabled={props.disabled || asking} onClick={press}>
        <svg class="btn__icon" aria-hidden="true" focusable="false">
          <use href={icon('lock-biometric')} />
        </svg>
        {/* both in one cell, so the button and the foot keep their size */}
        <span class="btn__labels" aria-live="polite">
          <span data-s="rest">{pressLabel(props.label)}</span>
          <span data-s="busy">{TEXTS.asking}</span>
        </span>
      </button>
    </>
  )
}

function Held(props: HoldProps) {
  const [holding, setHolding] = useState(false)
  // let go before the hold was done: the label says how long to hold, until the next press
  const [hint, setHint] = useState(false)
  const t = useRef<ReturnType<typeof setTimeout> | null>(null)
  const about = useId()
  const look = props.look
  const ms = look ? look.ms : HOLD_MS
  const stop = () => {
    if (t.current) {
      clearTimeout(t.current)
      setHint(true)
    }
    t.current = null
    setHolding(false)
  }
  const start = () => {
    if (props.disabled || t.current) return
    setHint(false)
    setHolding(true)
    t.current = setTimeout(() => {
      t.current = null
      setHolding(false)
      props.onDone()
    }, ms)
  }
  useEffect(() => stop, [])
  const tone = toneClass(props.tone)
  const hands = {
    onPointerDown: start,
    onPointerUp: stop,
    onPointerLeave: stop,
    onPointerCancel: stop,
    onKeyDown: (e: KeyboardEvent) => {
      if ((e.key === ' ' || e.key === 'Enter') && !e.repeat) {
        e.preventDefault()
        start()
      }
    },
    onKeyUp: (e: KeyboardEvent) => (e.key === ' ' || e.key === 'Enter') && stop(),
    onClick: (e: MouseEvent) => e.preventDefault(),
  }
  if (look) {
    return (
      <button
        type="button"
        class={`btn ${tone} hold hold--sweep hold--mid${holding ? ' is-holding' : ''}`}
        data-testid={props.testid}
        data-hint={hint ? 'yes' : undefined}
        data-hold-ms={ms}
        disabled={props.disabled}
        aria-label={props.label}
        aria-describedby={about}
        {...hands}
      >
        {/* every label in one cell, so the button keeps its width */}
        <span class="btn__labels" aria-live="polite">
          <span data-s="rest">{props.label}</span>
          <span data-s="hint">{HOLD_TEXTS.keep}</span>
        </span>
        <span class="hold__fill" aria-hidden="true" />
        <span id={about} class="sr-only">
          {HOLD_TEXTS.about}
        </span>
      </button>
    )
  }
  return (
    <button
      type="button"
      class={`btn ${tone} btn--hold${holding ? ' is-holding' : ''}`}
      data-testid={props.testid}
      data-hint={hint ? 'yes' : undefined}
      disabled={props.disabled}
      aria-label={`${props.label} (press and hold)`}
      {...hands}
    >
      <span class="btn__labels">
        <span data-s="rest" aria-live="polite">
          {hint ? TEXTS.holdHint(String(HOLD_MS / 1000)) : props.label}
        </span>
        <span data-s="hold">Keep holding</span>
      </span>
    </button>
  )
}

/** An amount rounded for reading (lib/amounts.ts), exact in its title, shown on hover, and in
 * data-value, in the smallest unit. `round`: 'up' for what leaves (a transfer out; "less than
 * 0.000001" below that), 'fee' for a fee and the most a transaction pays for its sending (three
 * significant digits, up), 'down' for what comes in or is held, 'exact' for an
 * amount the member typed. `unit`: "ETH", a token's symbol; `title`: the title in place of the
 * exact amount alone. */
export function Amount(props: { value: bigint; decimals: number; unit: string; round?: Rounding | 'exact' | 'fee'; testid?: string; title?: string }) {
  const a = amountAttrs(props.value, props.decimals, props.unit)
  const r = props.round ?? 'near'
  return (
    <span data-testid={props.testid} {...a} title={props.title ?? a.title}>
      {r === 'exact'
        ? exactUnits(props.value, props.decimals)
        : r === 'fee'
          ? feeUnits(props.value, props.decimals)
          : r === 'up'
            ? outUnits(props.value, props.decimals)
            : roundUnits(props.value, props.decimals, r)}
      {props.unit ? ` ${props.unit}` : ''}
    </span>
  )
}

/** An address cut short, whole in its title: "0x47550C…308cEb", both ends stressed, kept on one
 * line (#82; design/components.css, "Addresses"). Never fewer than six characters at each end. */
export function ShortAddr(props: { value: string }) {
  return (
    <code class="addr-short" title={props.value} data-address={props.value}>
      <span class="addr-short__end">{props.value.slice(0, 8)}</span>…<span class="addr-short__end">{props.value.slice(-6)}</span>
    </code>
  )
}

/** Where an address picture stands (design/components.css, "Address pictures"): 16 px in a line of
 * text, 24 px in a row of its own, 32 px beside an address in blocks. */
export type PicSize = 16 | 24 | 32

/** What the cue says, for a screen reader, where the row doesn't say it in words. */
export const HASH_WORDS = 'signs with hash-based keys'

/** An address's picture (design/components.css, "Address pictures"; design/visuals/addr-pic.js),
 * drawn from keccak-256 of its 20 bytes, so it shows at once and the checksum's capitals don't
 * change it. Decoration, never a check: the address stays beside it, whole or cut short. `hash`:
 * what signs for the address is known to sign with hash-based keys, from a signer check or verified Safe quorum, so a 24 or 32 px picture takes the
 * badge, the one cue; a 16 px picture never does, so an address with the cue takes 24 px. */
export function AddrPic(props: { address: string; size?: PicSize; hash?: boolean; class?: string }) {
  const size = props.size ?? 24
  const cls = ['addr-pic', size === 16 && 'addr-pic--sm', size === 32 && 'addr-pic--lg', props.class].filter(Boolean).join(' ')
  return (
    <span class={cls} aria-hidden="true" data-testid="addr-pic" data-size={size}>
      <svg class="addr-pic__svg" viewBox="0 0 8 8" shape-rendering="crispEdges" focusable="false">
        {picture(keccak256(props.address.toLowerCase() as Hex, 'bytes')).map((s, i) => (
          <path key={i} style={{ fill: `var(${s.fill})` }} d={s.d} />
        ))}
      </svg>
      {props.hash && size > 16 && (
        <span class="addr-pic__cue" data-testid="addr-cue">
          <svg viewBox={CUE.badge} focusable="false">
            <path d={CUE.path} />
          </svg>
        </span>
      )}
    </span>
  )
}

/** An address cut short in a line of text, its picture before it, the two on one line
 * (design/components.css, 40, .addr-pic-inline): 16 px, or where `hash`, 24 px with the badge and
 * the cue's words for a screen reader after the address. `copy`: with its copy icon (AddrCopy), where
 * the screen shows the address nowhere whole and the line isn't one tap target. */
export function PicAddr(props: { value: string; hash?: boolean; copy?: boolean }) {
  return (
    <span class="addr-pic-inline">
      <AddrPic address={props.value} size={props.hash ? 24 : 16} hash={props.hash} />
      {props.copy ? <AddrCopy value={props.value} /> : <ShortAddr value={props.value} />}
      {props.hash && <span class="sr-only">, {HASH_WORDS}</span>}
    </span>
  )
}
