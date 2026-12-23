import { useWallet } from '../wallet-context'
import { isIOS, mayHoldKeys } from '../lib/platform'
import { PRIVACY_PAGE } from '../lib/services'
import { flatTestnets } from '../lib/flat-networks'
import { Feedback } from '../feedback'
import { Panel, Screen, TurningMark, VersionLine, go } from '../ui'
import { AdminDeviceChoices, RESTORE_ROUTE } from './side-doors'
import { useLocalWallet } from './intro'

/** The welcome. `doors`: round 3's side doors under "Create a new wallet", "I have a wallet" and
 * "I have a Safe", and More options folding open where the manager key lives (round 3's admin key),
 * as they were on wallet-screens-3 (ed99eb5f, screens/onboarding.tsx; design/README.md, "More
 * options" on the welcome, 12 Dec) until #252 took them out; in the wallet in every build
 * (browser-wallet.tsx; Max, Q290, Q298) and on the play page (play/states-welcome.ts), where each
 * starts a setup and More options' phone and board make the wallet in this browser (Q285). */
export function Welcome(props: { fixture?: boolean; phone?: boolean; doors?: boolean } = {}) {
  const can = mayHoldKeys()
  return (
    <main class="screen" data-testid="welcome">
      <div class="body welcome">
        <h1 class="sr-only">Winterlock</h1>
        <TurningMark class="welcome__mark" />
        <p class="t-h1 welcome__claim" data-testid="welcome-what">
          Your wallet for the quantum and AI era.
        </p>
        {!can && <InstallFirst />}
        <div class="welcome__go" data-testid="welcome-choices">
          {props.fixture ? (
            <LocalChoice disabled={!can} />
          ) : (
            <>
              <p class="t-small" data-testid="welcome-networks">{flatTestnets() ? 'Sepolia, Arbitrum Sepolia or Base Sepolia' : 'Local Anvil'} · Test funds only · No backup</p>
              <Choice testid="welcome-create" primary disabled={!can} to="/setup/start/create" label="Create a new wallet" />
              {props.doors && <Choice testid="welcome-words" disabled={!can} to={RESTORE_ROUTE} label="I have recovery words" />}
              {props.phone && <Choice testid="welcome-phone" disabled={!can} to="/setup/start/phone" label="Pair Android Signer" />}
              {props.doors && (
                <div class="welcome__doors">
                  <Choice testid="welcome-wallet" disabled={!can} to="/setup/start/wallet" label="I have a wallet" />
                  <Choice testid="welcome-safe" disabled={!can} to="/setup/start/safe" label="I have a Safe" />
                </div>
              )}
            </>
          )}
        </div>
        {/* where else the manager key can live, opened in place; the password comes first (lock.tsx) */}
        {props.doors && !props.fixture && (
          <details class="disclosure disclosure--link welcome__more" data-testid="welcome-more">
            <summary class="disclosure__summary" data-testid="go-setup" onClick={openInPlace}>
              <span class="disclosure__link">More options</span>
            </summary>
            <div class="disclosure__body">
              <AdminDeviceChoices disabled={!can} onChoose={(d) => go(`/setup/device/${d}`)} />
            </div>
          </details>
        )}
        <div class="welcome__foot">
          <div class="t-small welcome__links">
            {!props.fixture && <><a href="#/settings">Settings</a> · </>}
            <a href={PRIVACY_PAGE} target="_blank" rel="noopener noreferrer" data-testid="welcome-privacy">
              Privacy
            </a>{' '}
            · <Feedback link />
          </div>
          <VersionLine />
        </div>
      </div>
    </main>
  )
}

/** More options opens where it is (Max, 18 Dec, on Q289: "it should stay in place and only the
 * camera jumps down to see all"): the link keeps its place over the welcome's foot, as its margin
 * is held at what it was closed, the choices open under it, and the screen scrolls just enough to
 * show them and the links, smoothly or at once with reduced motion (design/base.css). Closed, the
 * link rests at the foot again. */
function openInPlace(e: MouseEvent) {
  const more = (e.currentTarget as HTMLElement).parentElement as HTMLDetailsElement
  e.preventDefault()
  if (more.open) {
    more.open = false
    more.style.marginTop = ''
    return
  }
  more.style.marginTop = getComputedStyle(more).marginTop
  more.open = true
  const below = (more.nextElementSibling ?? more).getBoundingClientRect().bottom - innerHeight
  if (below > 0) scrollBy({ top: below })
}

function LocalChoice(props: { disabled: boolean }) {
  const status = useLocalWallet(useWallet().env.db)
  if (status === 'pending') return <p class="t-small">Checking this browser…</p>
  if (status === 'error') return <p class="error" role="alert">Couldn’t read this browser’s wallet. Reload to try again.</p>
  return (
    <>
      <p class="t-small" data-testid="welcome-local">Local Anvil wallet · Test funds only · No backup</p>
      {status === 'open' ? (
        <Choice testid="welcome-flat-open" primary disabled={props.disabled} to="/flat" label="Open local wallet" />
      ) : (
        <Choice testid="welcome-create" primary disabled={props.disabled} to="/flat" label="Create a new wallet" />
      )}
    </>
  )
}

/** One of the welcome's choices: its button. */
function Choice(props: { label: string; to: string; testid: string; primary?: boolean; disabled?: boolean }) {
  return (
    <button class={`btn ${props.primary ? 'btn--primary' : 'btn--secondary'}`} type="button" data-testid={props.testid} disabled={props.disabled} onClick={() => go(props.to)}>
      {props.label}
    </button>
  )
}

function InstallFirst() {
  return (
    <Panel title="Install the app first" tone="warn">
      <p>On iPhone and iPad, Safari deletes a website’s data after seven days without a visit, which would delete this device’s key. Installed apps keep theirs.</p>
      <p>
        <a href="#/install">How to install it</a>
      </p>
    </Panel>
  )
}

export function Install() {
  return (
    <Screen title="Install on iPhone or iPad" back="/" testid="install">
      <Panel>
        <ol class="step-list">
          <li>Open this page in Safari.</li>
          <li>
            Tap the <strong>Share</strong> button (the square with an arrow pointing up).
          </li>
          <li>
            Scroll down and tap <strong>Add to Home Screen</strong>, then <strong>Add</strong>.
          </li>
          <li>
            Open <strong>Winterlock</strong> from your home screen. From then on, always open it from there: the installed app and the Safari tab keep separate data.
          </li>
        </ol>
      </Panel>
      {isIOS() ? null : <p class="t-muted t-small">On this device the app works in the browser; installing it is optional.</p>}
    </Screen>
  )
}
