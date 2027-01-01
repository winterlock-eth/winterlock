// "Send it yourself", on the pending screen (screens/wallet-send.tsx): a signed transaction that
// waits goes out from the person's own account in place of a relayer (lib/own-send.ts). A fold:
// what it means, then "Prepare it for my account", which checks the saved transaction as a resend
// does (lib/flat-owner.ts, ownSendCall) and only then shows its bytes: the Safe's address and the
// data to copy, all of it as text for a tool, and the sending page's link where the build names one.
// Nothing here signs or sends. Under it, and by itself once the nonce is used (OwnSentHash), a
// field for the hash of the transaction the person's account sent, where the wallet doesn't find it.

import { useState } from 'preact/hooks'
import { type Hex, zeroAddress } from 'viem'
import type { Env } from '../lib/flows'
import { flatNetworkName } from '../lib/flat-networks'
import { type OwnCall, connectFlat, noteOwnTransaction, ownSendCall } from '../lib/flat-owner'
import { OWN_TEXTS, callJson, sendPage, sendPageLink } from '../lib/own-send'
import { Addr, Amount, CopyButton, ErrorLine, Progress, useAction } from '../ui'

/** The signed transaction that waits, as the fold needs it. */
export interface OwnSendOf {
  hash: Hex
  nonce: bigint
  /** the most the Safe pays its signed fee receiver; 0 where it was signed for the own account */
  total: bigint
  receiver?: string
}

/** The field for the hash of the transaction that the person's account sent. The person names it:
 * it is read from the chain and kept with the payment where the Safe's event in it names this
 * payment, and the screen's check goes on (`onFound`). `act`: the action of the fold it stands in;
 * by itself it has its own, and shows its steps and its error. `used`: the nonce, once it is used:
 * then whoever sent the transaction, its hash is asked for. */
export function OwnSentHash(props: { env: Env; hash: Hex; disabled: boolean; onFound: () => void; act?: ReturnType<typeof useAction>; used?: bigint }) {
  const own = useAction()
  const act = props.act ?? own
  const [sent, setSent] = useState('')
  const off = act.busy || props.disabled
  function useHash() {
    if (off || !sent.trim()) return
    void act.run(async (step) => {
      step(OWN_TEXTS.checkingHash)
      await noteOwnTransaction(props.env, await connectFlat(), props.hash, sent.trim() as Hex)
      setSent('')
      props.onFound()
    })
  }
  return (
    <div class="stack stack--sm" data-testid="own-send-sent">
      <p class="t-small t-muted">{props.used === undefined ? OWN_TEXTS.sentAlready : OWN_TEXTS.sentUsed(props.used)}</p>
      <input class="input input--mono" type="text" spellcheck={false} autocomplete="off" autocapitalize="none" aria-label={OWN_TEXTS.hash} placeholder="0x…" value={sent}
        data-testid="own-send-hash" disabled={off} onInput={e => setSent((e.target as HTMLInputElement).value)} />
      <div class="actions">
        <button type="button" class="btn btn--quiet" data-testid="own-send-use-hash" disabled={off || !sent.trim()} onClick={useHash}>
          {OWN_TEXTS.useHash}
        </button>
      </div>
      {!props.act && <Progress step={act.step} started={act.started} />}
      {!props.act && <ErrorLine error={act.error} />}
    </div>
  )
}

/** `what`: "payment", "transaction" or "cancellation", as the pending screen names it. `open`: the
 * fold starts open, where the transaction was signed for the own account. `onCancel`: the way to a
 * cancellation for the own account, where the screen offers one. */
export function OwnSend(props: { env: Env; pending: OwnSendOf; what: string; open: boolean; disabled: boolean; onCancel?: () => void; onFound?: () => void }) {
  const { env, pending, what } = props
  const act = useAction()
  const [call, setCall] = useState<OwnCall>()
  const relayed = pending.total > 0n && !!pending.receiver && pending.receiver !== zeroAddress
  // the bytes of another transaction are never shown for this one
  const shown = call?.hash === pending.hash ? call : undefined
  const page = sendPage()
  function prepare() {
    if (act.busy || props.disabled) return
    void act.run(async (step) => {
      step(OWN_TEXTS.preparing)
      setCall(await ownSendCall(env, await connectFlat(), pending.hash, step))
    })
  }
  return (
    <details class="disclosure" open={props.open} data-testid="own-send" data-relayed={String(relayed)}>
      <summary class="disclosure__summary">
        <span>{OWN_TEXTS.title}</span>
      </summary>
      <div class="disclosure__body">
        <p data-testid="own-send-what">{relayed ? OWN_TEXTS.signedRelayer(what) : OWN_TEXTS.signedOwn(what)}</p>
        {relayed && (
          <p data-testid="own-send-fee">
            {OWN_TEXTS.stillPays[0]} <Amount value={pending.total} decimals={18} unit="ETH" round="fee" /> {OWN_TEXTS.stillPays[1]}
          </p>
        )}
        {!shown ? (
          <div class="actions">
            <button type="button" class="btn btn--secondary" data-testid="own-send-prepare" disabled={act.busy || props.disabled} onClick={prepare}>
              {OWN_TEXTS.prepare}
            </button>
            {props.onCancel && (
              <button type="button" class="btn btn--quiet" data-testid="own-send-cancel" disabled={act.busy || props.disabled} onClick={props.onCancel}>
                {OWN_TEXTS.cancelInstead}
              </button>
            )}
          </div>
        ) : (
          <div class="stack stack--sm" data-testid="own-send-call" data-chain={shown.chain}>
            <p>{OWN_TEXTS.how(flatNetworkName(shown.chain))}</p>
            <Addr label={OWN_TEXTS.to} value={shown.to} full iconCopy testid="own-send-to" />
            <p data-testid="own-send-data" data-bytes={(shown.data.length - 2) / 2}>
              {OWN_TEXTS.data((shown.data.length - 2) / 2)} · <code class="t-small">{shown.data.slice(0, 10)}…{shown.data.slice(-8)}</code>
            </p>
            <div class="actions">
              <CopyButton text={shown.data} label={OWN_TEXTS.copyData} testid="own-send-copy-data" />
              <CopyButton text={callJson(shown)} label={OWN_TEXTS.copyAll} testid="own-send-copy-all" />
              {page && (
                <a class="btn btn--secondary" data-testid="own-send-page" href={sendPageLink(page, shown)} target="_blank" rel="noopener noreferrer">
                  {OWN_TEXTS.open}
                </a>
              )}
            </div>
            <p class="t-small t-muted">{OWN_TEXTS.after(pending.nonce)}</p>
          </div>
        )}
        {props.onFound && <OwnSentHash env={env} hash={pending.hash} disabled={props.disabled} onFound={props.onFound} act={act} />}
        <Progress step={act.step} started={act.started} />
        <ErrorLine error={act.error} />
      </div>
    </details>
  )
}
