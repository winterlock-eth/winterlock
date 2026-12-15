import type { RefObject } from 'preact'
import { useRef } from 'preact/hooks'
import { enabledChains } from './lib/chains'
import { ext } from './lib/extension'

// A fixed destination. Even a screen name or URL may contain account or site details: only the
// form's version field is filled in, with the app's version and network build, the browser and the
// operating system (feedbackDetails).
const FORM = 'https://github.com/winterlock-eth/winterlock/issues/new?template=tester-feedback.yml'

type Brand = { brand: string; version: string }

/** What the build's line is made of: the manifest's version (none outside the extension) and the
 * networks the build serves. */
export type BuildEnv = {
  version?: string
  local?: boolean
  networks: readonly { name: string; mainnet?: boolean }[]
}

/** What the details are made of: the build's (BuildEnv), and the browser's own short description of
 * itself, where it gives one. */
export type FeedbackEnv = BuildEnv & {
  userAgent: string
  userAgentData?: { brands?: readonly Brand[]; platform?: string }
}

// The first match names the browser: Edge, Opera and Chrome all say "Chrome/" too.
const BROWSERS: [string, RegExp][] = [
  ['Firefox', /Firefox\/(\d+)/],
  ['Edge', /Edg\/(\d+)/],
  ['Opera', /OPR\/(\d+)/],
  ['Chrome', /Chrome\/(\d+)/],
  ['Safari', /Version\/(\d+).* Safari\//],
]
// Android says "Linux" too, and an iPhone "Mac OS X".
const SYSTEMS: [string, RegExp][] = [
  ['Android', /Android/],
  ['iOS', /iPhone|iPad|iPod/],
  ['ChromeOS', /CrOS/],
  ['Windows', /Windows/],
  ['macOS', /Macintosh|Mac OS X/],
  ['Linux', /Linux/],
]

/** The browser's name and major version: from its brands (other than the made-up "Not A Brand" and,
 * when there's another, Chromium), else from the user agent. */
function browser(ua: string, brands: readonly Brand[] = []): string {
  const named = brands.filter((b) => !/not.a.brand/i.test(b.brand))
  const b = named.find((x) => x.brand !== 'Chromium') ?? named[0]
  if (b) return `${b.brand.replace(/^(Google|Microsoft) /, '')} ${b.version}`
  for (const [name, re] of BROWSERS) {
    const m = re.exec(ua)
    if (m) return `${name} ${m[1]}`
  }
  return 'an unknown browser'
}

function system(ua: string): string {
  return SYSTEMS.find(([, re]) => re.test(ua))?.[0] ?? 'an unknown system'
}

/** Local Anvil is a separate build, without public testnet access. */
const buildKind = (env: BuildEnv) => env.local ? 'local' : env.networks.some((n) => n.mainnet) ? 'mainnet' : 'testnet'

/** The app's version and build, and the networks the build serves, e.g. "Winterlock 0.4.0
 * (1a2b3c4d5e6f), testnet build (Sepolia)": the version line at the foot of the screen bar's menu,
 * the line the welcome's version copies (ui.tsx, VersionButton), and the start of the feedback
 * form's details. */
export function buildLine(env: BuildEnv): string {
  const app = env.version ? `Winterlock ${env.version}` : 'Winterlock web app'
  const build = `${buildKind(env)} build (${env.networks.map((n) => n.name).join(', ')})`
  return `${app}, ${build}`
}

/** The build's line in short, for the welcome's foot: the version without its build identifier
 * and the kind of build, e.g. "v0.4.0 · testnet"; "Web app · testnet" outside the extension. */
export function buildShort(env: BuildEnv): string {
  const version = env.version?.split(' ')[0]
  return `${version ? `v${version}` : 'Web app'} · ${buildKind(env)}`
}

/** The version line's name: what a tap does, and the whole line it copies. */
export const versionLabel = (line: string) => `Copy the version: ${line}`

/** One line for the form's version field, e.g. "Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build
 * (Sepolia); Chrome 131 on macOS". Never the full user agent. */
export function feedbackDetails(env: FeedbackEnv): string {
  const os = env.userAgentData?.platform || system(env.userAgent)
  return `${buildLine(env)}; ${browser(env.userAgent, env.userAgentData?.brands)} on ${os}`
}

/** The form with the details in its version field (GitHub's issue forms take `&<field id>=`). */
export const feedbackUrl = (details: string) => `${FORM}&version=${encodeURIComponent(details)}`

/** This build's: the version and build (version_name) from the extension's manifest, else its
 * version alone; none outside the extension. On the play page, the stand-in's manifest names the
 * play server's version, branch and commit (src/play/chrome.ts). */
export function buildEnv(): BuildEnv {
  const manifest = ext()?.runtime?.getManifest?.()
  const version = manifest?.version_name ?? manifest?.version
  if (import.meta.env.DEV && import.meta.env.VITE_FLAT_RPC) return { version, local: true, networks: [{ name: 'Local Anvil' }] }
  return { version, networks: enabledChains() }
}

/** This browser's: the build's (buildEnv), the browser and the operating system. */
export function feedbackEnv(): FeedbackEnv {
  return {
    ...buildEnv(),
    userAgent: navigator.userAgent,
    userAgentData: (navigator as Navigator & { userAgentData?: FeedbackEnv['userAgentData'] }).userAgentData,
  }
}

/** Feedback: the icon with its word (on Lock); or, as `link`, the word alone, a plain link among
 * the links beside it (the welcome's "Settings · Privacy · Feedback"). Either opens the dialog. The
 * screen bar's menu opens the same dialog (ui.tsx, BarMenu). */
export function Feedback({ link = false }: { link?: boolean }) {
  const dialog = useRef<HTMLDialogElement>(null)
  const open = () => dialog.current?.showModal()
  return (
    <>
      {link ? (
        <button type="button" class="feedback-link" aria-haspopup="dialog" data-testid="feedback" onClick={open}>
          Feedback
        </button>
      ) : (
        <button type="button" class="feedback" aria-label="Feedback" title="Feedback" aria-haspopup="dialog" data-testid="feedback" onClick={open}>
          <svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true">
            <path d="M3 4h18v13H10l-5 4v-4H3zM7 9h10M7 13h6" />
          </svg>
          Feedback
        </button>
      )}
      <FeedbackDialog dialog={dialog} />
    </>
  )
}

/** The warning before GitHub's form, and the form's link with the details filled in: `dialog`, its
 * element, which the opener shows with showModal(). */
export function FeedbackDialog(props: { dialog: RefObject<HTMLDialogElement> }) {
  const dialog = props.dialog
  const details = feedbackDetails(feedbackEnv())
  return (
    <dialog ref={dialog} class="feedback-dialog" aria-label="Give feedback">
      <div class="body">
        <h2 class="panel__title">Give feedback</h2>
        <p>Tell us about the extension or the offline phone app. GitHub will open a draft in a new tab. You choose what to post.</p>
        <div class="note note--pending">
          <p><strong>Your report and GitHub username will be public.</strong></p>
          <p>Leave out recovery words, passwords, keys, QR codes, screenshots, logs, addresses and transaction links.</p>
        </div>
        <p class="t-small">For a private report, contact the person who invited you. Winterlock attaches no wallet data.</p>
        <details class="disclosure" data-testid="feedback-filled">
          <summary class="disclosure__summary">What’s filled in</summary>
          <div class="disclosure__body">
            <p class="t-small" data-testid="feedback-details">{details}</p>
            <p class="t-small t-muted">GitHub puts it in the form’s version field, where you can edit or remove it before you post.</p>
          </div>
        </details>
        <div class="actions">
          <a class="btn btn--primary" href={feedbackUrl(details)} target="_blank" rel="noopener noreferrer" data-testid="feedback-github"
            onClick={() => dialog.current?.close()}>Open GitHub issue</a>
          <button type="button" class="btn btn--secondary" onClick={() => dialog.current?.close()}>Cancel</button>
        </div>
      </div>
    </dialog>
  )
}
