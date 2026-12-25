// Round 3's side doors, ported from branch wallet-screens-3 (ed99eb5f; PR #198, closed; gone from
// the wallet with #252, consolidation/wallet-boot, 15 Dec): More options' choices of where the
// manager key lives (screens/setup.tsx, AdminDeviceChoices), and the intro that "I have a wallet"
// and "I have a Safe" opened before the password (screens/intro.tsx, Intro). On the play page
// (play/states-welcome.ts) and in the wallet's welcome in every build (browser-wallet.tsx; Max,
// Q290, Q298), where each starts a setup (setupAt). More options cleaned up (Max, 18 Dec, on Q266: "now it feels packed
// with info I don't really understand"; Q274): one question and the phone's and the board's
// choices, a line each, no tips, no notes; the manager key as the glossary names it
// (design-system/glossary.md). The intros end on creating the wallet here first; the
// wallet's says so before its line on sending the funds in (Max, on Q289).

import { useEffect, useRef } from 'preact/hooks'
import { Chevron, Screen, ScreenFoot, go } from '../ui'
import type { ReadyPath } from './ready-over'

export type AdminDevice = 'phone' | 'board'

/** More options' words, in one place. */
export const MORE_TEXTS = {
  ask: 'Where should your manager key live?',
  phone: 'An old phone with Winterlock Signer',
  board: 'The Winterlock board, over USB',
} as const

export function AdminDeviceChoices(props: { onChoose(d: AdminDevice): void; disabled?: boolean }) {
  return (
    <>
      <p data-testid="admin-ask">{MORE_TEXTS.ask}</p>
      <div class="actions" data-testid="admin-choices">
        <button type="button" class="btn btn--secondary" data-testid="admin-phone" disabled={props.disabled} onClick={() => props.onChoose('phone')}>
          {MORE_TEXTS.phone}
        </button>
        <button type="button" class="btn btn--secondary" data-testid="admin-board" disabled={props.disabled} onClick={() => props.onChoose('board')}>
          {MORE_TEXTS.board}
        </button>
      </div>
    </>
  )
}

/** "I have a wallet" on the welcome: which one, first (HaveWallet; Max, Q411). */
export const HAVE_ROUTE = '/setup/start/wallet'
/** From there, "Winterlock recovery words" (screens/restore-wallet.tsx); the lock comes first
 * (screens/intro.tsx, passwordFirst). */
export const RESTORE_ROUTE = '/setup/start/words'

/** The welcome's choices that open on an intro. */
export type IntroKind = 'wallet' | 'safe'

const isKind = (x: unknown): x is IntroKind => x === 'wallet' || x === 'safe'

const INTRO_ROUTES: Record<IntroKind, string> = { wallet: `${HAVE_ROUTE}/other`, safe: '/setup/start/safe' }

/** The intro a route shows: #/setup/start/wallet/other and #/setup/start/safe, nothing after them. */
export const introAt = (path: string): IntroKind | null => (['wallet', 'safe'] as const).find((k) => INTRO_ROUTES[k] === path) ?? null

/** The intro's two ways out: Back to where it was opened, Create wallet on to the password and then the setup. */
export const introWays = (kind: IntroKind) => ({ back: kind === 'wallet' ? HAVE_ROUTE : '/', next: `/setup/start/${kind}/next` })

/** Where a wallet whose keys the offline phone holds starts: More options' phone. */
export const PHONE_SETUP = '/setup/device/phone'

/** The setup a route starts, by the path it came from, kept by the route through the password and
 * the review: the welcome's "Create a new wallet" at /setup/start/create, the intros' Create wallet
 * at /setup/start/wallet/next and /setup/start/safe/next, and More options' phone and board at
 * /setup/device/phone and /setup/device/board (Max, Q285): the board's makes the wallet in this
 * browser too, the phone's reads the phone's setup code first; null on any other route. */
export function setupAt(path: string): ReadyPath | null {
  if (path === '/setup/start/create') return 'create'
  const p = path.split('/').filter(Boolean)
  if (p.length === 4 && p[0] === 'setup' && p[1] === 'start' && isKind(p[2]) && p[3] === 'next') return p[2]
  return p.length === 3 && p[0] === 'setup' && p[1] === 'device' && (p[2] === 'phone' || p[2] === 'board') ? 'more' : null
}

/** Both intros' line on creating the wallet here first (Max, 18 Dec, on Q266: "it should all end
 * with the understanding -> you first need to create a winterlock wallet here and now"; Q275): the
 * Safe's last, the wallet's before its line on sending the funds in (Max, on Q289: "swap the
 * sentences"). */
const FIRST = 'First, create your Winterlock wallet here.'

/** The sentences of the intros, in one place: the screen's title, the Safe picture's label, the
 * lines, and the button. The pictures' other words are their own (design/visuals/intro.js, V-43). */
export const TEXTS = {
  wallet: {
    title: 'Another wallet',
    lines: ['Winterlock makes you a new wallet that signs with hash-based keys.', FIRST, 'Then send your funds into it from your other wallet.'],
  },
  safe: {
    title: 'I have a Safe',
    signer: 'Your Winterlock signer',
    lines: ['Your Safe gets one more signer: yours, signing with hash-based keys.', 'Then the Safe’s signers decide how it signs.', FIRST],
  },
  go: 'Create wallet',
} as const

export const HAVE_TEXTS = {
  title: 'I have a wallet',
  ask: 'What do you have?',
  words: ['Winterlock recovery words', '12 or 24 words from Winterlock. They bring that wallet back.'],
  other: ['Another wallet', 'MetaMask, Ledger or any other. Make a new wallet, then move your funds.'],
} as const

/** "I have a wallet": words that already rule a wallet with hash-based keys, or a wallet of another
 * make, whose keys can't become hash-based. */
export function HaveWallet() {
  const T = HAVE_TEXTS
  const row = ([title, line]: readonly [string, string], to: string, testid: string) => (
    <li>
      <button type="button" class="list-row list-row--link" data-testid={testid} onClick={() => go(to)}>
        <span class="list-row__main">
          <span class="list-row__title">{title}</span>
          <span class="list-row__meta">{line}</span>
        </span>
        <Chevron />
      </button>
    </li>
  )
  return (
    <Screen title={T.title} back="/" testid="have-wallet">
      <p>{T.ask}</p>
      <ul class="list">
        {row(T.words, RESTORE_ROUTE, 'have-words')}
        {row(T.other, INTRO_ROUTES.wallet, 'have-other')}
      </ul>
    </Screen>
  )
}

export function Intro(props: { kind: IntroKind }) {
  const ways = introWays(props.kind)
  const t = TEXTS[props.kind]
  return (
    <Screen title={t.title} back={ways.back} testid="intro" data={{ kind: props.kind }}>
      <IntroPicture key={props.kind} kind={props.kind} />
      <div class="intro__lines" data-testid="intro-lines">
        {t.lines.map((line) => (
          <p key={line}>{line}</p>
        ))}
      </div>
      <ScreenFoot testid="intro-foot">
        <button class="btn btn--primary" type="button" data-testid="intro-next" onClick={() => go(ways.next)}>
          {TEXTS.go}
        </button>
      </ScreenFoot>
    </Screen>
  )
}

/** The picture (V-43), mounted once its box is in the page; the script draws in it, with the
 * Safe's label given here, and mounts the turning mark (V-42) it draws on the wallet's. Keyed by
 * its kind, so the other intro gets a box of its own to draw in. */
function IntroPicture(props: { kind: IntroKind }) {
  const ref = useRef<HTMLDivElement>(null)
  useEffect(() => {
    const wlv = (window as unknown as { WLV?: { mountAll(root: Element): void } }).WLV
    const box = ref.current?.parentElement
    if (wlv && box) wlv.mountAll(box)
  }, [])
  return props.kind === 'wallet' ? (
    <div ref={ref} class="intro-pic intro-pic--wallet" data-v="V-43" data-testid="intro-picture" />
  ) : (
    <div ref={ref} class="intro-pic intro-pic--safe" data-v="V-43" data-testid="intro-picture" data-signer={TEXTS.safe.signer} />
  )
}
