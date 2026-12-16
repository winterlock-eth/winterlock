// Send in the play page's catalog (play/catalog.tsx): Send's screens (screens/send.tsx) through the
// catalog's own port (lib/send-port.ts). The list reads the account on every network it is on, as
// Home does; the form reads the token's balance and label on its own network; the review is the
// relayer stand-in's quote for the transfer (lib/safe-quote.ts, quoteTransfer), Max less the fee
// where the fee comes out of the amount (lib/send-max.ts), with the recipient checks and the
// warning lists' entries. Signing is a stand-in: nothing is signed and nothing is sent. After the
// hold the screen waits a moment, then says it was sent on the play page only, and leads Home.

import { useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { networksOf, readCtx, shownName } from '../lib/account-networks'
import { short } from '../lib/chain'
import type { Env } from '../lib/flows'
import { type Held, type Sorted, readLabel, sortedHoldings } from '../lib/held-tokens'
import { isIn } from '../lib/hidden-tokens'
import { quotesFor } from '../lib/prices'
import { type OwnAccounts, checkRecipient } from '../lib/recipients'
import { chainOffer } from '../lib/relayer'
import { mostPaid } from '../lib/safe'
import { quoteTransfer } from '../lib/safe-quote'
import { joinedSafes } from '../lib/safe-list'
import { type FeeCoin, quoteAll } from '../lib/send-max'
import type { ListRow, SendPort } from '../lib/send-port'
import { sendList, sendPick } from '../lib/send-routes'
import { listHits } from '../lib/warning-lists'
import { tokenPage } from '../screens/safe-shared'
import { Send, reviewTransfer, sendRoute } from '../screens/send'
import { useJoinedOwn } from '../screens/switcher'
import { knownLabel, readToken } from '../screens/token'
import { Screen, ScreenFoot } from '../ui'

export const TEXTS = {
  quoting: 'Asking the relayer for its quote',
  sending: 'Sending (play page only)',
  title: 'Send',
  sent: 'Sent (play page only)',
  home: 'Back to Home',
}

/** How long the stand-in signature takes before its result shows. */
export const SENT_WAIT_MS = 1000

/** The rows of Send's list on one network, `chain`, from its read (lib/held-tokens.ts,
 * sortedHoldings; `usdc`, the relayer's USDC there): its ETH, on another network than the list's
 * (`home`) only where it holds some; the relayer's USDC where it holds some and it isn't hidden;
 * then the other tokens Home lists there, none hidden and none that looks like spam. */
export function listRows(chain: number, home: number, h: Pick<Sorted, 'eth' | 'usdc' | 'main' | 'choice'>, usdc: Address | null): ListRow[] {
  const eth: ListRow[] = chain === home || (h.eth ?? 0n) > 0n ? [{ chain, token: null, symbol: 'ETH', decimals: 18, balance: h.eth ?? null }] : []
  const u: ListRow[] = usdc && h.usdc && !isIn(h.choice.hidden, usdc) ? [{ chain, token: usdc, symbol: 'USDC', decimals: 6, balance: h.usdc }] : []
  return [...eth, ...u, ...h.main.map((x: Held) => ({ chain, token: x.token, symbol: x.symbol, decimals: x.decimals, balance: x.balance }))]
}

/** The catalog's port for Send from `safe` on `chain`, its Home on `homeChain`; `owner`: the
 * member's signer contract, for the networks their own wallet is on; `own`: their own accounts as
 * the catalog knows them (useJoinedOwn). `sent`: called once the stand-in signature is done. */
export function catalogPort(env: Env, at: { chain: number; safe: Address; homeChain: number; owner: Address | null; own: OwnAccounts }, sent: () => void): SendPort {
  const { chain, safe, homeChain } = at
  const same = (a: string, b: string) => a.toLowerCase() === b.toLowerCase()
  return {
    chain,
    safe,
    homeChain,
    network: shownName(chain),
    canOther: true,
    paths: { home: `/safe/${homeChain}/${safe}`, list: sendList(homeChain, safe), pick: (c, t) => sendPick(c, safe, t, undefined, homeChain) },
    own: at.own,
    /** every network the account is on, the list's first; one that doesn't answer left out, the
     * list's own failure the list's */
    async rows() {
      const listed = (await joinedSafes(env.db).catch(() => [])).filter((e) => same(e.safe, safe)).map((e) => e.chain)
      const on = await networksOf(env.db, safe, at.owner, [chain, ...listed])
      const read = await Promise.all(
        [chain, ...on.filter((c) => c !== chain)].map(async (c) => {
          try {
            const ctx = await readCtx(env.db, c)
            const usdc = await chainOffer(env.db, c).then((o) => o.usdc, () => null)
            return listRows(c, chain, await sortedHoldings(env.db, ctx, safe, [], usdc), usdc)
          } catch (e) {
            if (c === chain) throw e
            return []
          }
        }),
      )
      return read.flat()
    },
    async token(t) {
      const got = await readToken(env.db, await readCtx(env.db, chain), safe, t, knownLabel(chain, t))
      return { label: got.label, balance: got.balance }
    },
    quotes: () => quotesFor(env.db, chain),
    async review(ask, step) {
      const ctx = await readCtx(env.db, chain)
      const label = ask.token === null ? null : (knownLabel(chain, ask.token) ?? (await readLabel(ctx, ask.token, env.db).catch(() => null)))
      const transfer = reviewTransfer(ask.to, ask.amount, ask.token, label)
      const usdc = await chainOffer(env.db, chain).then((o) => o.usdc, () => null)
      const checking = checkRecipient(env, ctx, { chain, safe, own: at.own, to: transfer.to, token: transfer.token, tokens: usdc ? [usdc] : [] })
      checking.catch(() => {})
      step(TEXTS.quoting)
      const quote = (t: typeof transfer) => quoteTransfer(env, chain, safe, t)
      // Max: all of the balance, the relayer's fee out of it where the coin sent pays it
      const coin: FeeCoin | null = !transfer.token ? 'ETH' : usdc && same(transfer.token, usdc) ? 'USDC' : null
      const got = ask.max && ask.balance !== null && transfer.amount === ask.balance ? await quoteAll(transfer, ask.balance, coin, quote) : { transfer, quoted: await quote(transfer), less: false }
      const checked = await checking.then(
        (c) => ({ check: c, away: null }),
        (e: unknown) => ({ check: null, away: short(e) }),
      )
      const listed = await listHits(env.db, { addresses: [got.transfer.to, ...(got.transfer.token ? [got.transfer.token] : [])] })
      const tx = got.quoted.tx
      return {
        ...got.transfer,
        nonce: Number(tx.nonce),
        fee: { total: mostPaid(tx), coin: got.quoted.quote.currency, receiver: tx.refundReceiver },
        less: got.less,
        check: checked.check,
        ...(checked.away ? { checkAway: checked.away } : {}),
        listed,
      }
    },
    // A stand-in for the signature: nothing is signed and nothing is sent. It waits a moment, as a
    // signature would, then the host shows the play page's result (SentStandIn).
    async sign(_review, step) {
      step(TEXTS.sending)
      await new Promise((r) => setTimeout(r, SENT_WAIT_MS))
      sent()
    },
  }
}

/** The stand-in signature's result: sent on the play page only, and the way back to `home`. */
export function SentStandIn(props: { home: string }) {
  return (
    <Screen title={TEXTS.title} back={props.home} testid="send-sent">
      <p data-testid="send-sent-note">{TEXTS.sent}</p>
      <ScreenFoot testid="send-sent-foot">
        <a class="btn btn--primary" href={`#${props.home}`} data-testid="send-sent-home">
          {TEXTS.home}
        </a>
      </ScreenFoot>
    </Screen>
  )
}

/** Send at /safe/{chain}/{safe}/send…, `rest` what follows "send" (screens/send.tsx, sendRoute):
 * its list, or its form on a token, through the catalog's port; after the stand-in signature, its
 * result. Nothing while the member's own accounts are read. */
export function CatalogSend(props: { chain: number; safe: Address; rest: string[] }) {
  const app = useApp()
  const own = useJoinedOwn()
  const [sent, setSent] = useState(false)
  if (!own) return null
  const route = sendRoute(props.rest)
  const homeChain = route.home ?? props.chain
  const port = catalogPort(app.env, { chain: props.chain, safe: props.safe, homeChain, owner: app.safeAccount ? getAddress(app.safeAccount.owner) : null, own }, () => setSent(true))
  if (sent) return <SentStandIn home={port.paths.home} />
  // a form opened from a token's page leads back to it; from the list, to the list
  const back = route.from === 'token' && route.token !== undefined ? tokenPage(homeChain, props.safe, route.token, props.chain) : undefined
  return <Send port={port} token={route.token} back={back} />
}
