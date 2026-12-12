import { useEffect, useState } from 'preact/hooks'
import { useApp } from '../app'
import { renewPaymentKeys } from '../lib/admin-flows'
import { myTrees, pendingSetup } from '../lib/admin-join'
import { chainById } from '../lib/chains'
import { type TreeRecord, txDeviceOf } from '../lib/db'
import { deviceBudget } from '../lib/keylog'
import { Addr, ErrorLine, Panel, Progress, useAction } from '../ui'

type Budget = Awaited<ReturnType<typeof deviceBudget>> | 'error'

/** One shared limit for this device's Safe messages and tree certificates across networks. */
export function useDeviceBudget(refresh: number) {
  const { env, adminDevice } = useApp()
  const dev = adminDevice!
  const [budget, setBudget] = useState<Budget>(null)
  useEffect(() => {
    let live = true
    deviceBudget(env.db, dev).then(
      (b) => live && setBudget(b),
      () => live && setBudget('error'),
    )
    return () => { live = false }
  }, [env.db, dev.publicKey, refresh])
  return budget
}

export function DeviceBudget({ budget, slot }: { budget: Budget; slot: number }) {
  if (budget === 'error') return <p class="error">Couldn’t read this device’s signature count. Keep this profile and check again.</p>
  if (!budget?.low) return null
  return (
    <Panel title={budget.left ? 'Device key running low' : 'Device key limit reached'} tone="warn" testid="device-key-budget">
      <p data-left={budget.left}>
        {budget.left} of 20,000 signatures left for new Safe messages and payment key enrolments across all networks. Existing payment keys still work while they last.
      </p>
      <p>
        Keep this profile. In a new browser profile, use “Pair this browser” with your existing signer and approve a free slot with your admin key.
        Join each Safe on each network and check the new keys work before retiring slot {slot}. Review any pending signatures first.
      </p>
      <a href="#/owner">Check your signer and slots</a>
    </Panel>
  )
}

/** Signing requires an explicit review. Refreshing only reads status and the Safe. */
export function PaymentKeys(props: { tree: TreeRecord; left: number; budget: Budget; refresh: () => void }) {
  const { env, adminDevice } = useApp()
  const dev = adminDevice!
  const { tree } = props
  const [review, setReview] = useState(false)
  const [submitted, setSubmitted] = useState(false)
  const act = useAction()
  const atLimit = props.budget !== 'error' && props.budget?.left === 0
  const [retry, setRetry] = useState(false)
  useEffect(() => {
    if (!atLimit || props.left > 0) return
    // A previous attempt may already have spent the very last signature. The core
    // can still retry its last digest, and a stored certificate needs no signature.
    let live = true
    myTrees(env.db, dev, tree.chain, tree.safe).then(
      (trees) => live && setRetry(trees.some((t) => t.start > tree.start)),
      () => live && setRetry(false),
    )
    return () => { live = false }
  }, [env.db, tree.id, atLimit, props.left])
  if (txDeviceOf(dev) !== 'browser' || !dev.seed || !dev.keptLeaves)
    return (
      <p data-testid="renew-unavailable">
        This profile can’t renew payment keys in the browser. Keep your current keys. Use another paired device or use your admin key to pair a fresh key in a free slot and join this Safe.
      </p>
    )
  if (props.left > 0) return <p>Renew here once the Safe reaches nonce {tree.start + 2 ** (tree.height - 1)}. Earlier renewal could invalidate pending signatures.</p>

  if (atLimit && !retry && !submitted) return <p>These payment keys have expired. Pair a new device key to continue.</p>

  async function submit() {
    const setup = await act.run((step) => renewPaymentKeys(env, dev, tree, step))
    setReview(false)
    setSubmitted(!!setup)
    props.refresh()
  }
  async function check() {
    const pending = await act.run(() => pendingSetup(env, tree.chain, tree.safe))
    if (pending === null || pending?.setup.status === 'refused') {
      setSubmitted(false)
      act.setError(pending?.setup.reason || 'The relayer did not complete the renewal. Check your Safe and try again.')
    }
    props.refresh()
  }
  if (act.busy) return <Progress step={act.step} started={act.started} />
  return (
    <>
      <ErrorLine error={act.error} />
      {submitted ? (
        <>
          <p role="status">Renewal requested. Waiting for the new keys to appear on the network.</p>
          <button type="button" class="btn btn--secondary" onClick={check} data-testid="renew-check">Check again</button>
        </>
      ) : review ? (
        <>
          <Addr label={`Safe on ${chainById(tree.chain).name}`} value={tree.safe} full />
          <p>
            This browser will {atLimit ? 'retry the recorded renewal' : 'sign a payment key certificate or reuse the previous one'} for slot {dev.slot}.
            This doesn’t authorise a payment or change your signer.
          </p>
          <p>The relayer pays for enrolment. Unless setup is free, the Safe repays the actual gas cost on its next transaction through the relayer.</p>
          <button type="button" class="btn btn--primary" onClick={submit} data-testid="renew-confirm">Approve renewal</button>
          <button type="button" class="btn btn--quiet" onClick={() => setReview(false)}>Cancel</button>
        </>
      ) : (
        <button type="button" class="btn btn--primary" onClick={() => setReview(true)} data-testid="renew-review">{atLimit ? 'Retry renewal' : 'Renew payment keys'}</button>
      )}
    </>
  )
}
