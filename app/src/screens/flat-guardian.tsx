import { useState } from 'preact/hooks'
import { type Hex } from 'viem'
import { useWallet } from '../wallet-context'
import { INITIAL_ERA, RECOVERY_ERA } from '../lib/flat-bootstrap'
import { openGuardian, reviewGuardian, signGuardian } from '../lib/flat-guardian'
import { Addr, CopyButton, ErrorLine, Panel, Progress, Screen, useAction } from '../ui'

function PublicKey({ label, value }: { label: string; value: Hex }) {
  return (
    <div class="addr">
      <span class="addr__label">{label}</span>
      <code style={{ overflowWrap: 'anywhere' }}>{value}</code>
    </div>
  )
}

export default function FlatGuardian() {
  const { env } = useWallet()
  const act = useAction()
  const [key, setKey] = useState<Hex>()
  const [request, setRequest] = useState('')
  const [review, setReview] = useState<ReturnType<typeof reviewGuardian>>()
  const [response, setResponse] = useState('')
  const skips = review?.nextEra !== undefined && review.nextEra !== RECOVERY_ERA

  function open() {
    void act.run(async step => {
      step('Opening the recovery key')
      setKey(await openGuardian(env))
    })
  }
  function inspect() {
    if (!key) return
    void act.run(async () => setReview(reviewGuardian(request, key)))
  }
  function sign() {
    if (!review) return
    void act.run(async step => {
      step('Recording and signing each chain’s request')
      setResponse(await signGuardian(env, review.request))
      setReview(undefined)
    })
  }

  return (
    <Screen title="Recovery guardian" back="/" testid="flat-guardian">
      <Panel title="Test network · Anvil" tone="warn">
        <p>Keep this key in a separate browser profile. Your password encrypts it here. Never copy or restore this profile.</p>
        <p>One guardian can authorize a replacement manager for the whole member account. Check the addresses and keys independently. This screen does not read chain state.</p>
      </Panel>
      {!key ? (
        <Panel title="Independent recovery key">
          <button type="button" class="btn btn--primary" disabled={act.busy} onClick={open} data-testid="guardian-open">Create or open guardian</button>
        </Panel>
      ) : (
        <>
          <Panel title="Original leanSphincs">
            <label class="field">Guardian public key
              <textarea class="input input--mono" rows={3} readOnly value={key} data-value={key} onFocus={e => e.currentTarget.select()} data-testid="guardian-key" />
            </label>
            <CopyButton text={key} label="Copy public key" />
            <label class="field">Request from the wallet
              <textarea class="input" rows={4} value={request} disabled={act.busy} spellcheck={false} data-testid="guardian-request"
                onInput={e => { setRequest(e.currentTarget.value); setReview(undefined); setResponse(''); act.setError(null) }} />
            </label>
            <button type="button" class="btn btn--secondary" disabled={act.busy || !request} onClick={inspect} data-testid="guardian-review">Review request</button>
          </Panel>
          {review && (
            <Panel title={review.successor ? 'Authorize a reset?' : 'Accept recovery authority?'} tone="warn">
              {review.nextEra === undefined ? <p>Local chain IDs {review.chains.join(', ')}</p> : review.chains.map(chain => (
                <p key={chain} data-testid={'guardian-era-' + chain}>Chain {chain} · era {String(INITIAL_ERA)} → {String(review.nextEra)}</p>
              ))}
              {skips && <p role="alert">This request skips eras. This guardian only signs the next era. Ask for a new request.</p>}
              <Addr full label="Member contract" value={review.owner} />
              <PublicKey label="Current manager public key · original leanSphincs" value={review.rotated} />
              <p>Group 2, row 0 · RECOVER only · All accounts using this member. No direct payments or messages.</p>
              {review.successor ? (
                <>
                  <PublicKey label="New manager public key · original leanSphincs" value={review.successor} />
                  <p>The reset invalidates every current key, including this guardian, on each listed chain. The new manager must also sign.</p>
                  <p>Anyone with both signatures can submit the reset. This choice binds the guardian to the same manager across both chains.</p>
                </>
              ) : (
                <p>Enrollment lets this guardian choose a new manager and replace every key on the listed chains. Only sign for a member you recognize.</p>
              )}
              <button type="button" class="btn btn--primary" disabled={act.busy || skips} onClick={sign} data-testid="guardian-sign">
                {review.successor ? 'Sign reset release' : 'Sign enrollment'}
              </button>
            </Panel>
          )}
          {response && (
            <Panel title="Return proof to the wallet" tone="ok">
              <label class="field">Copy this signed response
                <textarea class="input" rows={5} readOnly value={response} onFocus={e => e.currentTarget.select()} data-testid="guardian-response" />
              </label>
              <CopyButton text={response} label="Copy response" />
            </Panel>
          )}
        </>
      )}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
    </Screen>
  )
}
