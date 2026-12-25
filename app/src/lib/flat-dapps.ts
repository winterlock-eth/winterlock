// A connection lasts for one top-level page and one open flat wallet. A connected page can read
// the local chain (FLAT_READS), ask for guarded Safe messages and send one transaction at a time
// (flat-site-tx.ts says what it hears). Every request is bound to the page's origin and tab, and
// each message or transaction gets its own review and hold in the side panel.
import { type Hex, getTypesForEIP712Domain, toHex } from 'viem'
import { WETH, movesOf, transfersOf } from './balance-changes'
import { type MessageCheck, type MessageView, checkTypedAccounts, personalBytes, personalMessage, typedMessage } from './dapp-message'
import { type DappListener, broadcast } from './dapp-port'
import { CODE, RpcFail, USER_REJECTED, printable } from './dapp-rpc'
import { checkedIntent } from './flat-intent'
import {
  type Env, type FlatAccount, type Local, FLAT_VAULT_LOCK, TwoUnconfirmedError, flatMessage, flatPayment, readFlat,
  checkPhoneVote, requireNextPayment, requireReviewedAccount,
} from './flat-owner'
import { LOW_ETH, LowEth, withFlatRefund } from './flat-relay'
import { type SiteCall, FLAT_READS, SITE_TX, flatRead, parseSiteTx, siteIntent } from './flat-site-tx'
import { type CallReview, reviewCall, reviewTokenCall } from './flat-transfer'
import { noteTokens } from './held-tokens'
import { quietRefusal, noteRejected } from './quiet'
import { type SafeTx, mostPaid } from './safe'
import { PhoneCancelled, refuseWhilePhoneAsks } from './signer-exchange'
import { assertUnlocked, isLocked } from './sealed'
import { submit } from './submit-strip'

type Message = {
  method: 'personal_sign' | 'eth_signTypedData_v4'
  hash: Hex
  body: string
  permit: boolean
  view?: MessageView
  check?: MessageCheck
}

/** A site's transaction as the member reviews it: the wallet's own review of its intent (the
 * relayer's quote, the one-time key, the address book), the Safe transaction with the quoted
 * refund, and the site's fields that the wallet ignored. */
export interface SiteTx {
  review: CallReview
  tx: SafeTx
  ignored: string[]
}

type Step = (label: string) => void

export interface FlatAsk {
  id: number
  origin: string
  chain: number
  message?: Message
  /** a transaction: 'checking' until the wallet's checks are done */
  tx?: SiteTx | 'checking'
  /** why the wallet refused the site's last transaction; the site has heard it already, or its
   * first sentence (LOW_ETH) */
  refused?: string
  approve(step?: Step): Promise<void>
  reject(): void
}

const rejected = () => new RpcFail(CODE.rejected, USER_REJECTED)
const closed = () => new RpcFail(4900, 'The local wallet is no longer connected.')
const busy = () => new RpcFail(SITE_TX.busy, 'A signed payment from this Safe is pending in the wallet. Resolve it there before sending another transaction.')
/** What the page hears once its transaction is signed and saved, whatever fails after that: never a
 * refusal, as the payment may have executed. It needs no read of the wallet, which may be locked. */
const signed = () => new RpcFail(SITE_TX.pending, 'The wallet signed this transaction, and its outcome is pending. Check it in the wallet before sending it again.')
const MESSAGES = new Set(['personal_sign', 'eth_signTypedData_v4'])
const stepNone: Step = () => {}

/** A refusal the page hears in its message, and the review in its own words (`review`). */
class Refusal extends RpcFail {
  constructor(message: string, readonly review: string) {
    super(SITE_TX.refused, message)
  }
}

/** Where the wallet's ETH doesn't cover a site's transaction and the relayer's fee (lib/flat-relay.ts,
 * LowEth): the page hears LOW_ETH's first sentence; the review says too what the wallet holds
 * (`balance`), what the transaction sends (`value`) and, where a quote said it, the most the fee
 * takes. */
export const lowEth = (balance: bigint, value: bigint, fee?: bigint) => new Refusal(LOW_ETH.said, new LowEth(balance, value, fee).message)

/** The wallet's own refusals (a plain Error, written for the member) reach the page with their
 * words; an RPC, relayer or network failure as a generic refusal. */
function refusal(e: unknown, code: number = SITE_TX.refused) {
  if (e instanceof PhoneCancelled) return rejected()
  if (e instanceof RpcFail) return e
  return new RpcFail(code, e instanceof Error && e.constructor === Error ? e.message : 'The wallet could not check this transaction. See the wallet for details.')
}

/** Use the same decoder as the side panel. Never display a truncated
 * message, sign a bare hash, or accept a typed request for another network. */
export function flatSiteMessage(wallet: Pick<FlatAccount, 'safe' | 'owner'>, chain: number, method: string, params: unknown): Message {
  if (method !== 'personal_sign' && method !== 'eth_signTypedData_v4')
    throw new RpcFail(CODE.unsupported, 'The local wallet supports only personal_sign and eth_signTypedData_v4.')
  if (!Array.isArray(params) || params.length !== 2)
    throw new RpcFail(CODE.params, 'Expected one message and the connected Safe.')
  if (method === 'personal_sign') {
    const { hash, view } = personalMessage(params, wallet.safe)
    const bytes = personalBytes(params, wallet.safe)
    if (!bytes.length || bytes.length === 32 || bytes.length > 2000)
      throw new RpcFail(CODE.params, 'Use a nonempty message of up to 2000 bytes. The local wallet refuses 32-byte hashes.')
    return { method, hash, body: view.text ?? view.hex!, permit: false, view }
  }
  const { hash, view } = typedMessage(params, wallet.safe, chain)
  const data = view.typed!.data!
  if (data.domain.chainId == null) throw new RpcFail(CODE.params, 'The local wallet requires a chainId in the typed domain.')
  // viem uses an explicit EIP712Domain if supplied. With an inferred
  // domain a string-valued chainId can be omitted from the signed hash.
  const fields = data.types.EIP712Domain ?? getTypesForEIP712Domain({ domain: data.domain })
  const chainFields = fields.filter(f => f.name === 'chainId')
  if (chainFields.length !== 1 || chainFields[0].type !== 'uint256' || data.primaryType === 'EIP712Domain')
    throw new RpcFail(CODE.params, 'The signed domain must include the local chainId as uint256.')
  const check = checkTypedAccounts({ wallet: true, accounts: [[wallet.safe, 'site'], [wallet.owner, 'owner']] }, data)
  if (check?.privately) throw rejected()
  if (check?.refused) throw new RpcFail(CODE.params, check.told ?? check.refused)
  const raw = JSON.stringify(data, null, 2)
  if (raw.length > 8000) throw new RpcFail(CODE.params, 'The typed request is too large to review.')
  return { method, hash, body: raw.split('\n').map(line => printable(line, 8001)).join('\n'), permit: !!view.typed?.permit, view }
}

/** The wallet's checks of a site's call before the member sees it, as for its own payments: the
 * Safe and its key as reviewed, no pending payment that blocks the next (requireNextPayment), the intent's own rules, the live checks, the
 * relayer's quote, and value plus fee within the balance. */
async function reviewSiteTx(env: Env, local: Local, wallet: FlatAccount, call: SiteCall, site: string): Promise<SiteTx> {
  const current = await readFlat(env, local)
  await requireNextPayment(env, local, current.nonce).catch(e => {
    throw e instanceof TwoUnconfirmedError ? new RpcFail(SITE_TX.busy, e.message) : busy()
  })
  requireReviewedAccount(wallet, current)
  const intent = siteIntent(local.chain, current.safe, call, current.nonce)
  try {
    checkedIntent(local.chain, current, intent)
  } catch (e) {
    throw refusal(e, SITE_TX.invalid)
  }
  if (intent.kind === 'call' && intent.value > current.balance)
    throw new RpcFail(SITE_TX.refused, 'The Safe’s balance does not cover the value of this transaction.')
  const review = await (intent.kind === 'erc20'
    ? reviewTokenCall(env.db, local, current, intent.token, intent.to, intent.amount, site)
    : reviewCall(env.db, local, current, { to: intent.to, value: intent.value, data: intent.data }, site)
  ).catch(e => { throw e instanceof LowEth ? lowEth(e.balance, e.value, e.fee) : e })
  const tx = review.quote ? withFlatRefund(review.tx, review.quote) : review.tx
  if (tx.value + mostPaid(tx) > current.balance) throw lowEth(current.balance, tx.value, mostPaid(tx))
  return { review, tx, ignored: call.ignored }
}

/** The site bar's view of the connections: which page is connected in a tab, and its own
 * Disconnect; for Connected sites, every page connected to this listener, each with its tab. */
export interface FlatListener extends DappListener {
  connected(tab: number, origin: string): boolean
  connections(): { tab: number; origin: string }[]
  disconnect(tab: number, origin: string): void
}

export function flatDapps(env: Env, local: Local, wallet: FlatAccount, display: (ask?: FlatAsk) => void, settled: () => void = () => {}, changed: () => void = () => {}): FlatListener {
  if (![31337, 31338].includes(local.chain) || wallet.cosigner) throw new Error('Expected a local single-owner Safe.')
  const connections = new Map<number, string>()
  let next = 0
  let shown: number | undefined
  const show = (ask?: FlatAsk) => {
    shown = ask?.id
    display(ask)
  }
  // `finishes`: an approved transaction, which completes even if its page goes
  let pending: { tab: number; started: boolean; finishes: boolean; cancel(error: RpcFail): void } | undefined
  let stopped = false

  /** Reserve the one review slot for a page's request, or refuse it. */
  function reserve(origin: string, tab: number, reject: (e: RpcFail) => void) {
    const quiet = quietRefusal(origin, 0)
    if (quiet) throw quiet
    if (pending) throw new RpcFail(SITE_TX.waiting, 'Another request is waiting for review.')
    const current = {
      tab,
      started: false,
      finishes: false,
      cancel(error: RpcFail) {
        if (pending !== current) return
        pending = undefined
        show()
        reject(error)
      },
    }
    pending = current
    return current
  }

  function transaction(origin: string, tab: number, params: unknown) {
    const call = parseSiteTx(wallet.safe, local.chain, params)
    return new Promise<Hex>((resolve, reject) => {
      const current = reserve(origin, tab, reject)
      const id = ++next
      const base = { id, origin, chain: local.chain }
      const reject_ = () => {
        if (current.started || pending !== current) return
        noteRejected(origin)
        current.cancel(rejected())
      }
      show({ ...base, tx: 'checking', reject: reject_, async approve() {} })
      reviewSiteTx(env, local, wallet, call, origin).then(tx => {
        if (pending !== current) return
        show({
          ...base, tx, reject: reject_,
          async approve(step = stepNone) {
            if (current.started || pending !== current || connections.get(tab) !== origin) return
            current.started = current.finishes = true
            // Once the signed payment is saved in this browser, the sheet closes and the strip
            // says it goes out (submit-strip.ts); the delivery goes on here, and the page hears
            // its outcome when it ends: the hash, or, however the delivery failed, that it is pending.
            const out = submit('sending', local.chain, wallet.safe, s => flatPayment(env, local, tx.review.intent, s, tx.review.quote, tx.review.tree, tx.review.wallet, origin), step)
            out.saved.then(() => { if (pending === current && shown === id) show() }, () => {})
            try {
              const receipt = await out.done
              const moved = movesOf(wallet.safe, transfersOf(receipt.logs, null, WETH[local.chain])).flatMap(m => (m.asset.kind === 'erc20' ? [m.asset.token] : []))
              if (moved.length) await noteTokens(env.db, local.chain, wallet.safe, moved).catch(() => {})
              resolve(receipt.transactionHash)
            } catch (e) {
              reject(await out.saved.then(signed, () => refusal(e)))
              throw e
            } finally {
              if (pending === current) pending = undefined
              show()
              settled()
            }
          },
        })
      }, e => {
        if (pending !== current) return
        const error = refusal(e)
        pending = undefined
        show({ ...base, refused: error instanceof Refusal ? error.review : error.message, reject: () => { if (shown === id) show() }, async approve() {} })
        reject(error)
      })
    })
  }

  function ask(origin: string, tab: number, message?: Message, params: unknown[] = []) {
    return new Promise((resolve, reject) => {
      const current = reserve(origin, tab, reject)
      show({
        id: ++next, origin, chain: local.chain, message,
        reject() {
          if (current.started || pending !== current) return
          const refused = message?.check?.refused
          if (!refused) noteRejected(origin)
          current.cancel(refused ? new RpcFail(CODE.params, `Winterlock doesn’t sign this: ${refused}`) : rejected())
        },
        async approve() {
          if (message && wallet.holder) await refuseWhilePhoneAsks()
          if (current.started || pending !== current || message?.check?.refused) return
          current.started = true
          try {
            const result = await navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
              if (pending !== current) throw closed()
              if (message) return flatMessage(env, local, message.hash, wallet, { site: origin, content: { method: message.method, params } })
              requireReviewedAccount(wallet, await readFlat(env, local))
              return [wallet.safe]
            })
            if (pending !== current) return
            if (message && isLocked(env.db))
              throw new Error('Winterlock locked before the site got the signature. The site did not get it.')
            assertUnlocked(env.db)
            if (!message) {
              connections.set(tab, origin)
              changed()
            }
            pending = undefined
            show()
            resolve(result)
            if (!message) broadcast()
          } catch (e) {
            // The phone's request was closed: a rejection of this message, and the page stays connected.
            if (e instanceof PhoneCancelled) {
              current.cancel(rejected())
              throw e
            }
            if (pending === current && connections.delete(tab)) {
              changed()
              broadcast()
            }
            current.cancel(closed())
            throw e
          }
        },
      })
    })
  }

  function drop(tab: number) {
    if (connections.delete(tab)) changed()
    // A transaction the member approved finishes, and the panel shows its outcome.
    if (pending?.tab === tab && !pending.finishes) pending.cancel(closed())
  }

  return {
    connected: (tab, origin) => connections.get(tab) === origin,
    connections: () => [...connections].map(([tab, origin]) => ({ tab, origin })),
    disconnect(tab, origin) {
      if (connections.get(tab) !== origin) return
      drop(tab)
      broadcast()
    },
    async answer(origin, tab, method, params) {
      if (stopped) throw closed()
      assertUnlocked(env.db)
      if (method === 'eth_chainId') return toHex(local.chain)
      if (method === 'net_version') return String(local.chain)
      const connected = connections.get(tab) === origin
      if (method === 'eth_accounts' || (method === 'eth_requestAccounts' && connected))
        return connected ? [wallet.safe] : []
      if (method === 'wallet_sendCalls')
        throw new RpcFail(CODE.unsupported, 'The local wallet does not send batches. Send one transaction at a time.')
      if (method !== 'eth_requestAccounts' && method !== 'eth_sendTransaction' && !MESSAGES.has(method) && !FLAT_READS.has(method))
        throw new RpcFail(CODE.unsupported, `${printable(method, 60)} is not supported by the local wallet.`)
      if (!connected && method !== 'eth_requestAccounts') throw new RpcFail(4100, 'Connect this page first.')
      if (method === 'eth_requestAccounts') return ask(origin, tab, undefined)
      if (method === 'eth_sendTransaction') return transaction(origin, tab, params)
      if (FLAT_READS.has(method)) return flatRead(local.client.transport.url!, method, params)
      const message = flatSiteMessage(wallet, local.chain, method, params)
      // What the phone doesn't sign opens as a refusal, with its reason.
      if (wallet.holder) await checkPhoneVote(env.db, local.chain, wallet, { method: message.method, params: params as unknown[] }, origin).catch((e: Error) => { message.check = { refused: e.message } })
      return ask(origin, tab, message, params as unknown[])
    },
    error(e) {
      // The page may hear parameter errors, never details of a stored key or RPC failure.
      return e instanceof RpcFail ? { code: e.code, message: e.message, ...e.data !== undefined ? { data: e.data } : {} } : { code: 4900, message: closed().message }
    },
    dropTab: drop,
    close() {
      stopped = true
      connections.clear()
      if (!pending?.finishes) pending?.cancel(closed())
    },
  }
}
