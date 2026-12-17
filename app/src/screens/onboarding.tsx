import { useWallet } from '../wallet-context'
import { isIOS, mayHoldKeys } from '../lib/platform'
import { PRIVACY_PAGE } from '../lib/services'
import { flatTestnets } from '../lib/flat-networks'
import { Feedback } from '../feedback'
import { Panel, Screen, TurningMark, VersionLine, go } from '../ui'
import { useLocalWallet } from './intro'

export function Welcome(props: { fixture?: boolean; phone?: boolean } = {}) {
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
              {props.phone && <Choice testid="welcome-phone" disabled={!can} to="/setup/start/phone" label="Pair Android Signer" />}
            </>
          )}
        </div>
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
