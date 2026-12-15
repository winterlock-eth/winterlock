// The intro before the password, for two of the welcome's choices: "I have a wallet"
// (#/setup/start/wallet) and "I have a Safe" (#/setup/start/safe) open on a short screen that says
// what the setup does, with a picture in characters (V-43, design/visuals/intro.js, which
// src/main.tsx loads). Next goes on to the password and the setup as before, at
// #/setup/start/{wallet|safe}/next; Back returns to the welcome, and the password's Back to the
// intro. "Create a new wallet" has no intro. The intro is no step of the setup's step bar.

import { useEffect, useRef, useState } from 'preact/hooks'
import { browserWallet } from '../lib/browser-profile'
import { Screen, ScreenFoot, go } from '../ui'

/** Only a development server with a configured local relayer changes the
 * welcome screen. The explicit /flat route still works for direct local tests. */
export const localOnboarding = () => import.meta.env.DEV && !!import.meta.env.VITE_FLAT_RELAYER?.trim()

/** Check only the presence of the encrypted setting, even while locked. A
 * password alone can also mean the user backed out before creating a wallet. */
export function hasLocalWallet(db: IDBDatabase): Promise<boolean> {
  return new Promise((resolve, reject) => {
    const req = db.transaction('settings').objectStore('settings').getKey('flat-owner.v1')
    req.onsuccess = () => resolve(req.result !== undefined)
    req.onerror = () => reject(req.error)
  })
}

export function useLocalWallet(db: IDBDatabase) {
  const [status, setStatus] = useState<'pending' | 'open' | 'create' | 'error'>('pending')
  useEffect(() => {
    if (!localOnboarding() && !browserWallet) return
    let active = true
    hasLocalWallet(db).then(
      exists => active && setStatus(exists ? 'open' : 'create'),
      () => active && setStatus('error'),
    )
    return () => { active = false }
  }, [db])
  return status
}

/** The welcome's choices that open on an intro. */
export type IntroKind = 'wallet' | 'safe'

const isKind = (x: unknown): x is IntroKind => x === 'wallet' || x === 'safe'

/** The intro a route shows: #/setup/start/wallet and #/setup/start/safe, nothing after them. */
export function introAt(path: string): IntroKind | null {
  const p = path.split('/').filter(Boolean)
  return p.length === 3 && p[0] === 'setup' && p[1] === 'start' && isKind(p[2]) ? p[2] : null
}

/** The intro's two ways out: Back to the welcome, Next on to the password and then the setup. */
export const introWays = (kind: IntroKind) => ({ back: '/', next: `/setup/start/${kind}/next` })

export const flatRoute = (path = '') => import.meta.env.DEV && ['/flat', '/flat/chains', '/flat/guardian'].includes(path)

/** Whether a route asks for the password first while none is set: a setup's does, an intro's
 * doesn't, as its Next leads there (screens/lock.tsx, VaultGate). */
export const passwordFirst = (path: string) => (path.startsWith('/setup') && !introAt(path)) || flatRoute(path)

/** Where the password's Back goes: to the intro it came from, else to the welcome. */
export function passwordBack(path = ''): string {
  const p = path.split('/').filter(Boolean)
  return p.length === 4 && p[0] === 'setup' && p[1] === 'start' && isKind(p[2]) && p[3] === 'next' ? `/setup/start/${p[2]}` : '/'
}

/** The sentences of the intros, in one place: the screen's title, the picture's labels, the lines. */
export const TEXTS = {
  wallet: {
    title: 'I have a wallet',
    from: 'Your wallet now',
    to: 'Winterlock Wallet',
    lines: ['Winterlock makes you a new wallet that signs with hash-based keys.', 'Then you send your funds into it from your wallet now.'],
  },
  safe: {
    title: 'I have a Safe',
    signer: 'Your Winterlock signer',
    lines: ['Your Safe gets one more signer: yours, signing with hash-based keys.', 'Then the Safe’s signers decide how it signs.'],
  },
} as const

export function Intro(props: { kind: IntroKind }) {
  const ways = introWays(props.kind)
  const t = TEXTS[props.kind]
  return (
    <Screen title={t.title} back={ways.back} testid="intro" data={{ kind: props.kind }}>
      <IntroPicture kind={props.kind} />
      <div class="intro__lines" data-testid="intro-lines">
        {t.lines.map((line) => (
          <p key={line}>{line}</p>
        ))}
      </div>
      <ScreenFoot testid="intro-foot">
        <button class="btn btn--primary" type="button" data-testid="intro-next" onClick={() => go(ways.next)}>
          Next
        </button>
      </ScreenFoot>
    </Screen>
  )
}

/** The picture (V-43), mounted once its box is in the page; the script draws in it, with the
 * labels given here. */
function IntroPicture(props: { kind: IntroKind }) {
  const ref = useRef<HTMLDivElement>(null)
  useEffect(() => {
    const wlv = (window as unknown as { WLV?: { mountAll(root: Element): void } }).WLV
    const box = ref.current?.parentElement
    if (wlv && box) wlv.mountAll(box)
  }, [])
  return props.kind === 'wallet' ? (
    <div ref={ref} class="intro-pic intro-pic--wallet" data-v="V-43" data-testid="intro-picture" data-from={TEXTS.wallet.from} data-to={TEXTS.wallet.to} />
  ) : (
    <div ref={ref} class="intro-pic intro-pic--safe" data-v="V-43" data-testid="intro-picture" data-signer={TEXTS.safe.signer} />
  )
}
