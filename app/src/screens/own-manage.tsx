// "Send it yourself" for a management call (lib/own-manage.ts): the removal or the addition of a
// device's key, a shared Safe's payment key, a change of recovery words. A fold on the screen that
// starts the call. "Sign and prepare it for my account" runs the screen's own flow for the person's
// own account: it signs as usual and asks no relayer, and where it would send, the fold shows the
// call: the network, the address and the data to copy, all of it as text, the sending page's link
// where the build names one, and until when it is valid. "Check the chain" runs the flow again
// without signing anything: done, it tells the screen; else it says that the call isn't on the
// chain yet. Nothing here sends.

import { useEffect, useState } from 'preact/hooks'
import { flatNetworkName } from '../lib/flat-networks'
import { type Local, connectFlat } from '../lib/flat-owner'
import { OWN_MANAGE_TEXTS as T, type OwnCallOf, OwnCallReady, OwnNotSent, ownCallDeadline, ownLocal, timeLeft } from '../lib/own-manage'
import { callJson, sendPage, sendPageLink } from '../lib/own-send'
import { Addr, CopyButton, ErrorLine, Progress, useAction } from '../ui'

/** `flow`: the screen's own flow,
 * run with the connection it is given; it ends once the chain shows what it is for. `signed`: the
 * signing is done before (a change of words), so the button only prepares. `connect`: the
 * connection the flow runs on, the wallet's own network where the screen names none. `onDone`: the
 * chain shows it. `open`: the fold starts open, after the relayer failed. `disabled`: while the
 * screen's own action runs. `onCall`: the deadline of the prepared call that shows, or undefined
 * where none does: the screen's own lines then say who pays and when it is sent. */
export function OwnManage(props: {
  flow: (local: Local, step: (label: string) => void) => Promise<unknown>
  onDone: () => void
  connect?: () => Promise<Local>
  signed?: boolean
  open?: boolean
  disabled?: boolean
  /** a change of words: the network the fold is for, in its title */
  network?: string
  onCall?: (deadline: bigint | undefined) => void
  testid?: string
}) {
  const act = useAction()
  const [call, setCall] = useState<OwnCallOf & { deadline: bigint }>()
  const [note, setNote] = useState('')
  const [, tick] = useState(0)
  // the time left counts down while a call is shown
  useEffect(() => {
    if (!call) return
    const timer = setInterval(() => tick((n) => n + 1), 1000)
    return () => clearInterval(timer)
  }, [call])
  useEffect(() => props.onCall?.(call?.deadline), [call?.deadline])
  const page = sendPage()
  const busy = act.busy || !!props.disabled
  /** Runs the screen's flow for the own account. `checkOnly`: it signs nothing new. */
  function run(checkOnly: boolean) {
    if (busy) return
    setNote('')
    void act.run(async (step) => {
      step(checkOnly ? T.checking : T.preparing)
      const local = ownLocal(await (props.connect ?? connectFlat)(), checkOnly)
      try {
        await props.flow(local, step)
      } catch (e) {
        if (e instanceof OwnNotSent) {
          // the keys changed since: what is shown no longer counts
          if (e.moved) setCall(undefined)
          return setNote(e.message)
        }
        if (!(e instanceof OwnCallReady)) throw e
        // looked, and the call comes back: it isn't on the chain
        if (checkOnly) setNote(T.notYet)
        return setCall({ ...e.call, deadline: ownCallDeadline(e.call) })
      }
      setCall(undefined)
      props.onDone()
    })
  }
  const left = call && timeLeft(call.deadline, Date.now())
  return (
    <details class="disclosure" open={props.open || !!call} data-testid={props.testid ?? 'own-manage'}>
      <summary class="disclosure__summary">
        <span>{props.network ? T.on(props.network) : T.title}</span>
      </summary>
      <div class="disclosure__body">
        <p data-testid="own-manage-what">{T.note(!!props.signed)}</p>
        {!call ? (
          <div class="actions">
            <button type="button" class="btn btn--secondary" data-testid="own-manage-prepare" disabled={busy} onClick={() => run(false)}>
              {props.signed ? T.prepareSigned : T.prepare}
            </button>
          </div>
        ) : (
          <div class="stack stack--sm" data-testid="own-manage-call" data-chain={call.chain}>
            <p>{T.how(flatNetworkName(call.chain))}</p>
            <Addr label={T.to} value={call.to} full iconCopy testid="own-manage-to" />
            <p data-testid="own-manage-data" data-bytes={(call.data.length - 2) / 2}>
              {T.data((call.data.length - 2) / 2)} · <code class="t-small">{call.data.slice(0, 10)}…{call.data.slice(-8)}</code>
            </p>
            <p data-testid="own-manage-until" data-over={String(left!.over)} class={left!.over ? 't-danger' : undefined}>
              {left!.over ? T.over(left!.at) : T.until(left!.at, left!.left)}
            </p>
            {!left!.over && (
              <div class="actions">
                <CopyButton text={call.data} label={T.copyData} testid="own-manage-copy-data" />
                <CopyButton text={callJson(call)} label={T.copyAll} testid="own-manage-copy-all" />
                {page && (
                  <a class="btn btn--secondary" data-testid="own-manage-page" href={sendPageLink(page, call)} target="_blank" rel="noopener noreferrer">
                    {T.open}
                  </a>
                )}
              </div>
            )}
            <div class="actions">
              {left!.over
                ? <button type="button" class="btn btn--secondary" data-testid="own-manage-prepare" disabled={busy} onClick={() => run(false)}>{props.signed ? T.prepareSigned : T.prepare}</button>
                : <button type="button" class="btn btn--secondary" data-testid="own-manage-check" disabled={busy} onClick={() => run(true)}>{T.check}</button>}
            </div>
          </div>
        )}
        {note && <p class="t-small" data-testid="own-manage-note">{note}</p>}
        <Progress step={act.step} started={act.started} />
        <ErrorLine error={act.error} />
      </div>
    </details>
  )
}
