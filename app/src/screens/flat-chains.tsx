import { useState } from 'preact/hooks'
import { useWallet } from '../wallet-context'
import { flatManagerSession } from '../core/flat-manager-client'
import { INITIAL_ERA, RECOVERY_ERA } from '../lib/flat-bootstrap'
import { type Action, type Report, reconcile } from '../lib/flat-chains'
import { Addr, CopyButton, ErrorLine, Panel, Progress, Screen, useAction } from '../ui'

const labels = {
  ready: 'Both Safes created', rotated: 'Verifier rotation complete',
  enrolled: 'Guardian enrolled on both chains', recovered: 'Recovery complete',
}
const urls = [import.meta.env.VITE_FLAT_RPC, import.meta.env.VITE_FLAT_SECOND_RPC] as const
const guardianUrl = import.meta.env.VITE_FLAT_GUARDIAN

export default function FlatChains() {
  const { env } = useWallet()
  const act = useAction()
  const [report, setReport] = useState<Report>()
  const [identity, setIdentity] = useState('')
  const [guardian, setGuardian] = useState('')
  const [response, setResponse] = useState('')
  function run(action: Action, input?: string) {
    void act.run(async step => {
      const member = flatManagerSession()
      try {
        step('Opening the two-chain wallet')
        const next = await reconcile(env, member, urls, action, input, step)
        setResponse('')
        setReport(next)
      } finally { member.end() }
    })
  }
  const button = (action: Action, label: string, input?: string) =>
    <button class="btn btn--primary" disabled={act.busy || input === ''} data-testid={'chains-' + action}
      type="button" onClick={() => run(action, input)}>{label}</button>
  return (
    <Screen title="One identity, two chains" back="/" testid="flat-chains">
      <Panel title="Disposable local test" tone="warn">
        <p>These keys are separate from your other wallets. Each chain keeps its current authorities until it includes a change. Check both before relying on retirement or recovery.</p>
        {!urls.every(Boolean) ? <p>Start <code>npm run flat:chains</code> in the app folder.</p>
          : !report && button('setup', 'Create or reopen two local Safes')}
      </Panel>
      {!report && urls.every(Boolean) && (
        <Panel title="Lost the original wallet?">
          <p>In a fresh profile, find an enrolled identity by its public address. You need the independent guardian to reset it.</p>
          <label class="field">Signing identity
            <input class="input" value={identity} disabled={act.busy} data-testid="chains-identity" onInput={e => setIdentity(e.currentTarget.value)} />
          </label>
          {button('discover', 'Find enrolled identity', identity)}
        </Panel>
      )}
      {report && <>
        <Panel title={report.complete ? labels[report.goal] : 'Changes still unconfirmed'} tone={report.complete ? 'ok' : 'warn'}>
          <p data-testid="chains-status" data-value={report.complete ? report.goal : 'pending'}>
            {report.complete ? 'Both chains agree on the current keys and profiles.' : 'Only verified chains show current inclusion.'}
          </p>
          <Addr value={report.owner} full label="Signing identity" testid="chains-owner" />
          {report.safe && <Addr value={report.safe} full label="Safe" testid="chains-safe" />}
        </Panel>
        {report.views.map(({ chain, state, remaining, error, simulated }) => (
          <Panel key={chain} title={'Chain ' + chain} tone={error ? 'warn' : undefined}>
            <p data-testid={'chain-' + chain} data-value={error ? 'unknown' : state?.stage}>
              {error ? 'Inclusion unknown · ' + error : 'Verified at block ' + state!.block}
            </p>
            {error && state && <p>Last verified at block {state.block}</p>}
            {state && <>
              {state.manager && <Addr label={'Manager · era ' + state.era} value={state.manager} />}
              {state.guardian ? <Addr label="Recovery authority" value={state.guardian} /> : <p>No recovery authority</p>}
              {state.device && <Addr label={'Payment device · Safe nonce ' + state.nonce} value={state.device} />}
              <p>leanSphincsF · {state.f}<br />Original leanSphincs · {state.original ? 'active' : 'inactive'}</p>
            </>}
            {remaining.length > 0 && <p>{error ? 'Recheck before proceeding' : 'Still needed'} · {remaining.join(' → ')}</p>}
            {simulated && <p data-testid={'simulation-' + chain}>Safe accepted the current device in simulation.</p>}
          </Panel>
        ))}
        <Panel title="Next steps">
          <button class="btn btn--secondary" type="button" data-testid="chains-check" disabled={act.busy} onClick={() => run('check')}>Check both chains</button>
          {!report.complete && button('resume', 'Resume missing changes')}
          {report.complete && report.goal === 'ready' && <>
            <p>Move management to a fresh original leanSphincs key, permanently retire leanSphincsF and authorize a Safe payment device.</p>
            {button('rotate', 'Rotate and retire leanSphincsF')}
          </>}
          {report.complete && report.goal !== 'ready' && (!report.publicOnly || report.goal === 'recovered') && <>
            <p>Check a signed zero-value Safe transaction without sending it.</p>
            {button('simulate', 'Simulate on both chains')}
          </>}
        </Panel>
        {report.complete && report.goal === 'rotated' && (
          <Panel title="Optional recovery" tone="warn">
            <p>One guardian can replace all keys. Open the guardian in a separate browser profile and copy its public key here. This choice is fixed for this exercise.</p>
            <p><code style={{ overflowWrap: 'anywhere' }}>{guardianUrl}</code></p>
            <label class="field">Guardian public key
              <input class="input" value={guardian} disabled={act.busy} data-testid="chains-key" onInput={e => setGuardian(e.currentTarget.value)} />
            </label>
            {button('enroll', 'Prepare guardian enrollment', guardian)}
          </Panel>
        )}
        {(report.complete || report.publicOnly) && report.goal === 'enrolled' && (
          <Panel title="Replace all keys" tone="warn">
            <p>Create a fresh manager and request a reset from era {String(INITIAL_ERA)} to era {String(RECOVERY_ERA)}. Once approved, this removes the current manager, payment device and guardian on each chain.</p>
            {button('recover', 'Prepare recovery')}
          </Panel>
        )}
        {report.request && (
          <Panel title="Guardian approval">
            {report.guardian && <Addr label="Expected guardian" value={report.guardian} />}
            {report.successor && <p>Replacement manager<br /><code style={{ overflowWrap: 'anywhere' }}>{report.successor}</code></p>}
            {report.resetChains.map(chain => (
              <p key={chain} data-testid={'chains-era-' + chain}>Chain {chain} · era {String(INITIAL_ERA)} → {String(RECOVERY_ERA)}</p>
            ))}
            <label class="field">Copy this request to the separate guardian
              <textarea class="input" rows={4} readOnly data-testid="chains-request" value={report.request} onFocus={e => e.currentTarget.select()} />
            </label>
            <CopyButton text={report.request} label="Copy request" />
            <label class="field">Signed response
              <textarea class="input" rows={4} spellcheck={false} data-testid="chains-response" disabled={act.busy} value={response} onInput={e => setResponse(e.currentTarget.value)} />
            </label>
            {button('apply', report.successor ? 'Accept and reset' : 'Confirm enrollment', response)}
          </Panel>
        )}
      </>}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
    </Screen>
  )
}
