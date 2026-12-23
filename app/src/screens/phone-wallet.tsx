import { useEffect, useRef, useState } from 'preact/hooks'
import { listen } from '../../../android/lab/microphone'
import { inExtension } from '../lib/extension'
import { exactUnits } from '../lib/amounts'
import { transferIntent } from '../lib/flat-transfer'
import { connectFlat } from '../lib/flat-owner'
import { PAIR_REPLY, phoneSetup } from '../lib/phone-pair'
import { phoneAction, type PhoneView } from '../lib/phone-wallet'
import { useWallet } from '../wallet-context'
import { Addr, ErrorLine, HoldButton, Panel, Progress, Qr, Screen, useAction } from '../ui'

const eth = (value: bigint) => exactUnits(value, 18) + ' ETH'
const profile = (cold: boolean) => cold ? 'Manager and payments on Android' : 'Manager on Android · Payments in this browser'

function Material({ label, value, testid }: { label: string; value: string; testid?: string }) {
  return <div><p class="t-small">{label}</p><p class="mono" style={{ overflowWrap: 'anywhere' }} data-testid={testid} data-value={value}>{value}</p></div>
}

function Listen({ disabled, size, receive }: { disabled: boolean; size: number; receive: (bytes: Uint8Array) => void }) {
  const capture = useRef<AbortController>()
  const [status, setStatus] = useState('')
  const [error, setError] = useState<string | null>(null)
  function stop() {
    capture.current?.abort()
    capture.current = undefined
    setStatus('')
  }
  useEffect(() => {
    window.addEventListener('pagehide', stop)
    return () => { window.removeEventListener('pagehide', stop); stop() }
  }, [])
  async function begin() {
    if (capture.current || disabled) return
    const { signal } = capture.current = new AbortController()
    setStatus('Opening microphone…')
    setError(null)
    function fail(message: string) {
      if (signal.aborted) return
      stop()
      setError(message)
    }
    try {
      await listen(signal, (have, need) => {
        if (!signal.aborted) setStatus(have + ' of ' + need + ' packets. Replay the same reply if needed.')
      }, bytes => {
        if (signal.aborted) return
        if (bytes.length !== size) return fail('Unexpected reply. Check the step on the phone and try again.')
        stop()
        receive(bytes)
      }, fail)
      if (!signal.aborted) setStatus('Listening. Tap Play audio on the phone.')
    } catch {
      fail('Could not open the microphone. Check microphone access and try again.')
    }
  }
  return (
    <>
      {status ? <>
        <p role="status" data-testid="phone-listening">{status}</p>
        <button class="btn btn--secondary" type="button" onClick={stop}>Stop listening</button>
      </> : <button class="btn btn--primary" disabled={disabled} data-testid="phone-listen" type="button" onClick={begin}>Listen for audio</button>}
      <ErrorLine error={error} />
    </>
  )
}

export default function PhoneWallet() {
  const { env } = useWallet()
  const act = useAction()
  const [view, setView] = useState<PhoneView | null>()
  const [setup, setSetup] = useState<Uint8Array>()
  const [reply, setReply] = useState<Uint8Array>()
  const [amount, setAmount] = useState('')
  const [to, setTo] = useState('')
  const [confirmCancel, setConfirmCancel] = useState(false)
  const [review, setReview] = useState(false)
  const running = useRef(false)
  function run(action: Parameters<typeof phoneAction>[2]) {
    if (running.current) return
    running.current = true
    void act.run(async step => {
      step(action.kind === 'pair' ? 'Verifying both manager approvals' : 'Checking the local Safe')
      const next = await phoneAction(env, await connectFlat(), action)
      setView(next)
      setSetup(undefined)
      setReply(undefined)
      setConfirmCancel(false)
      setReview(false)
      setAmount('')
      setTo('')
    }).finally(() => { running.current = false })
  }
  useEffect(() => run({ kind: 'open' }), [])
  const { pending, pair, wallet } = view ?? {}
  const busy = act.busy
  const received = setup && phoneSetup(setup)
  const title = wallet ? pending ? 'Review payment' : 'Android companion' : 'Pair Android Signer'
  return (
    <Screen title={title} testid="phone-wallet" back={view ? '/settings' : '/'}>
      <p class="t-small">Local Anvil · Chain 31337 · Test funds only</p>
      {inExtension() && !busy && <a class="t-small" href="index.html#/setup/start/phone" target="_blank" rel="noopener noreferrer">Open companion in a tab</a>}
      {view === null && <>
        <p>Open Winterlock Signer (Flat Lab). Make new test words, choose where to sign payments and finish the paper check. Keep your words on the phone.</p>
        {received && setup ? <>
          <Panel title={profile(received.cold)}>
            <Material value={received.manager} label="Manager public key" />
            <p>One local Safe, two payment nonces. The browser supplies the chain information. The phone cannot check it independently.</p>
            <p>{received.cold ? 'This browser stores no signing key.' : 'This browser will create an encrypted payment key. Keep this browser profile.'}</p>
          </Panel>
          <button type="button" class="btn btn--primary" disabled={busy} data-testid="phone-prepare" onClick={() => run({ kind: 'start', setup })}>Prepare pairing</button>
          <button type="button" class="btn btn--secondary" disabled={busy} onClick={() => setSetup(undefined)}>Listen again</button>
        </> : <>
          <p>Listen here, then play the public setup on the phone. Audio is decoded locally. People nearby can record replies.</p>
          <Listen size={65} disabled={busy} receive={bytes => {
            try { phoneSetup(bytes); setSetup(bytes); act.setError(null) }
            catch { act.setError('Invalid phone setup. Play the public setup again.') }
          }} />
        </>}
      </>}
      {view && pair && <>
        <p data-testid="phone-profile">{profile(pair.cold)}</p>
        <Addr value={pair.safe} label="Safe" testid="phone-safe" full />
        {!wallet ? <>
          <p>Scan on Android. Compare all five values before approving payments for Safe nonces 0 and 1.</p>
          <Qr text={pair.request} alphanumeric label="Android pairing request" />
          <Addr value={pair.owner} label="Owner" full />
          <Material value={pair.manager} label="Manager public key" />
          <Material value={pair.key.material} label="Payment key" />
          <Material value={pair.fingerprint} label="Registration fingerprint" testid="phone-registration" />
          {reply ? <>
            <HoldButton signs testid="phone-install" label="Verify and enable payments" disabled={busy} onDone={() => run({ kind: 'pair', id: view.id, reply })} />
            <button type="button" class="btn btn--secondary" disabled={busy} onClick={() => setReply(undefined)}>Listen again</button>
          </> : <>
            <p>The pairing reply takes up to five minutes. If interrupted, reopen this profile and replay the same reply.</p>
            <Listen size={PAIR_REPLY} disabled={busy} receive={setReply} />
          </>}
        </> : <>
          <p data-testid="phone-balance">{eth(wallet.balance)} · Safe nonce {String(wallet.nonce)}</p>
          {pending ? <Panel title={pending.cancel ? 'Cancel this payment' : 'Send ETH'} key={view.id}>
            <Addr value={pending.to} full label={pending.cancel ? 'Original recipient' : 'Recipient'} />
            <p>{pending.cancel ? 'Original amount ' : ''}{eth(BigInt(pending.wei))} · Nonce {pending.nonce} · No refund</p>
            {pending.cancel && <p>The cancellation sends 0 ETH to this Safe. It must execute before the original payment.</p>}
            {confirmCancel ? <>
              <p>Keep this nonce for a cancellation. You will no longer be able to submit this payment here.</p>
              <HoldButton signs testid="phone-confirm-cancel" label="Prepare cancellation" disabled={busy} onDone={() => run({ kind: 'cancel', id: view.id })} />
              <button type="button" class="btn btn--secondary" onClick={() => setConfirmCancel(false)}>Back</button>
            </> : <>
              {pending.signed ? <>
                <p>Signed and saved. You can reopen this profile to submit it later.</p>
                <HoldButton label={pending.cancel ? 'Send cancellation' : 'Send payment'} testid="phone-send" signs disabled={busy} onDone={() => run({ kind: 'send', id: view.id })} />
              </> : pair.cold ? <>
                <p>Scan this request, check it on Android, then play the signed reply. Anyone with the reply can submit this transaction.</p>
                <Qr text={pending.request} alphanumeric label="Android signing request" />
                <Listen size={1704} disabled={busy} receive={bytes => run({ kind: 'receive', id: view.id, reply: bytes })} />
              </> : <HoldButton label={pending.cancel ? 'Sign cancellation' : 'Sign payment'} testid="phone-sign" signs disabled={busy} onDone={() => run({ kind: 'sign', id: view.id })} />}
              {!pending.cancel && <button class="btn btn--secondary" data-testid="phone-cancel" type="button" disabled={busy} onClick={() => setConfirmCancel(true)}>Review cancellation</button>}
            </>}
          </Panel> : <>
            {view.last && <p data-testid="phone-outcome">{view.last.status === 'paid' ? 'Payment confirmed' : view.last.status === 'cancelled' ? 'Cancellation confirmed' : 'Another transaction used this nonce. Check the chain.'}</p>}
            {wallet.nonce >= 2n ? <p data-testid="phone-exhausted">Both payment nonces are used. This local pairing has no further payment authority.</p> :
              <Panel title="Send ETH">
                {wallet.balance === 0n && <button class="btn btn--secondary" type="button" disabled={busy} data-testid="phone-fund"
                  onClick={() => run({ kind: 'fund', id: view.id })}>Add 1 test ETH</button>}
                {review ? <>
                  <Addr label="Recipient" value={to} full />
                  <p>{amount} ETH · No refund. Once prepared, this request can only be repeated or cancelled.</p>
                  <button type="button" class="btn btn--primary" data-testid="phone-request" disabled={busy} onClick={() => run({ kind: 'prepare', id: view.id, to, amount, nonce: wallet.nonce })}>Prepare request</button>
                  <button type="button" class="btn btn--secondary" disabled={busy} onClick={() => setReview(false)}>Edit</button>
                </> : <>
                  <label>Recipient<input class="input" data-testid="phone-to" value={to} onInput={e => setTo(e.currentTarget.value)} /></label>
                  <label>Amount in ETH<input class="input" data-testid="phone-amount" inputMode="decimal" value={amount} onInput={e => setAmount(e.currentTarget.value)} /></label>
                  <button class="btn btn--primary" data-testid="phone-review" type="button" disabled={busy || !to || !amount} onClick={() => {
                    try {
                      const { tx } = transferIntent(wallet, to, amount)
                      setTo(tx.to)
                      setAmount(exactUnits(tx.value, 18))
                      act.setError(null)
                      setReview(true)
                    } catch (e) { act.setError((e as Error).message) }
                  }}>Review</button>
                </>}
              </Panel>}
          </>}
        </>}
      </>}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {(wallet || act.error) && <button class="btn btn--secondary" type="button" data-testid="phone-refresh" disabled={busy} onClick={() => run({ kind: 'open' })}>Refresh</button>}
    </Screen>
  )
}
