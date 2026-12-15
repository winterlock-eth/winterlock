// What the hosted relayer's answers say to the person on the test networks (#273): each refusal a
// short, plain sentence, and the relayer's terms for a network (GET /). A refusal is
// { error, code?, ...extra }; 429 and 503 also carry Retry-After. The relayer's own words, which
// can be technical, stand only after a refusal without a code, in brackets.

/** A refusal as the relayer answered it. `retryAfter` in seconds, from the Retry-After header. */
export interface Refusal {
  status: number
  code?: string
  error?: string
  extra?: Record<string, unknown>
  retryAfter?: number
}

/** A time of day in the person's own time zone, as 01:00. */
export const clockTime = (d: Date) => d.toLocaleTimeString([], { hour: '2-digit', minute: '2-digit', hourCycle: 'h23' })

type Options = { now?: number; time?: (d: Date) => string }

/** When to try again, from Retry-After. */
export function retryText(seconds: number | undefined, { now = Date.now(), time = clockTime }: Options = {}): string {
  if (!seconds || seconds <= 0) return 'Try again shortly.'
  if (seconds <= 60) return seconds > 45 ? 'Try again in a minute.' : `Try again in ${seconds} seconds.`
  if (seconds < 3600) return `Try again in ${Math.ceil(seconds / 60)} minutes.`
  return `Try again after ${time(new Date(now + seconds * 1000))} your time.`
}

/** The relayer's words, short, in brackets, for a refusal without a code. */
function said(error: string | undefined) {
  const text = (error ?? '').replace(/\s+/g, ' ').trim().replace(/[.:;]+$/, '')
  return text ? ` (${text.length > 160 ? text.slice(0, 159) + '…' : text})` : ''
}

/** When today's free setups start again: the refusal's resetsAt, else its Retry-After. */
function resetText(r: Refusal, o: Options) {
  const at = Date.parse(String(r.extra?.resetsAt ?? ''))
  const when = Number.isFinite(at) ? at : r.retryAfter ? (o.now ?? Date.now()) + r.retryAfter * 1000 : NaN
  return Number.isFinite(when) ? ` They reset at ${(o.time ?? clockTime)(new Date(when))} your time.` : ''
}

/** The sentence for a refusal on `network`. */
export function refusalText(r: Refusal, network: string, o: Options = {}): string {
  const again = retryText(r.retryAfter, o)
  switch (r.code) {
    case 'setup_daily_cap': return `Today’s free setups on ${network} are used up.${resetText(r, o)}`
    case 'setup_off': return `The relayer doesn’t set up wallets on ${network}.`
    case 'chain_not_served': return `The relayer doesn’t serve ${network} right now. ${again}`
    case 'setup_pending': return `Your setup was sent and isn’t confirmed yet. ${again}`
    case 'setup_not_sent': return `The relayer couldn’t send your setup. ${again}`
    case 'setup_too_large': return 'This setup is too large for the relayer.'
    case 'setup_too_much_gas': return `This setup needs more gas than the relayer allows on ${network}.`
    case 'rate_limited': return `Too many requests to the relayer. ${again}`
    case 'too_large': return 'This request is too large for the relayer.'
    case 'not_json': return 'The relayer couldn’t read the request.'
    case 'busy_new_safes':
    case 'busy_node_calls': return `The relayer is busy. ${again}`
    case 'node_failed': return `The relayer’s connection to ${network} failed. ${again}`
    case 'queue_signature_too_large':
    case 'queue_data_too_large':
    case 'signatures_too_large': return 'This transaction is too large for the relayer.'
    case 'queue_nonce_ahead': return 'The relayer doesn’t take a transaction this far ahead of the Safe’s nonce.'
    case 'too_many_owners': return 'The relayer doesn’t serve a Safe with this many owners.'
    case 'queue_new_safes_full':
    case 'queue_full': return 'The relayer’s queue is full. Try again later.'
    case 'waiting_per_safe': return 'This Safe already has transactions waiting at the relayer. Wait until they are sent.'
  }
  if (r.code?.startsWith('queue_')) return `The relayer’s queue doesn’t take this transaction${said(r.error)}.`
  if (r.status === 422) return `The relayer found this request invalid${said(r.error)}.`
  if (r.status === 400) return `The relayer can’t take this request${said(r.error)}.`
  if (r.status === 429) return `Too many requests to the relayer. ${again}`
  if (r.status === 503) return `The relayer is unavailable. ${again}`
  return `The relayer refused the request${said(r.error ?? String(r.status))}.`
}

/** A network's terms at the relayer (GET /, testnet mode). */
export interface RelayerTerms {
  served: boolean
  reason?: string
  /** free setups a day (UTC): absent where the relayer sets up none */
  setups?: { perDay: number; leftToday: number; resetsAt: string }
  /** the first balance a new Safe's setup brings, in USDC's millionths */
  grant?: { usdc: bigint; perDay: number; leftToday: number }
}

/** USDC's millionths in words: 2 USDC, 0.5 USDC. */
const usdc = (millionths: bigint) => {
  const whole = millionths / 1_000_000n
  const part = (millionths % 1_000_000n).toString().padStart(6, '0').replace(/0+$/, '')
  return `${whole}${part ? '.' + part : ''} test USDC`
}

/** What a setup on `network` gets from the relayer today, in short lines. `open` is false where a
 * setup isn't expected to pass: then the first line says why. */
export function termsText(t: RelayerTerms, network: string, o: Options = {}): { open: boolean; lines: string[] } {
  if (!t.served) return { open: false, lines: [`The relayer doesn’t serve ${network} right now.`] }
  if (!t.setups) return { open: false, lines: [`The relayer doesn’t set up wallets on ${network}.`] }
  const { perDay, leftToday } = t.setups
  if (leftToday <= 0) return { open: false, lines: [refusalText({ status: 429, code: 'setup_daily_cap', extra: { resetsAt: t.setups.resetsAt } }, network, o)] }
  const lines = [`Setup is free: ${leftToday} of ${perDay} left today on ${network}.`]
  if (t.grant && t.grant.usdc > 0n && t.grant.leftToday > 0) lines.push(`A new wallet gets ${usdc(t.grant.usdc)} with its setup (${t.grant.leftToday} left today).`)
  return { open: true, lines }
}
