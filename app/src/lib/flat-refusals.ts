// What the hosted relayer's answers say to the person on the test networks (#273): each refusal a
// short, plain sentence, and the relayer's terms for a network (GET /). A refusal is
// { error, code?, ...extra }; 429 and 503 also carry Retry-After. The relayer's own words, which
// can be technical, stand only after a refusal without a code, in brackets.
import { formatEther, formatUnits } from 'viem'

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

/** A sentence's end with the other way: "Try again after 01:00 your time, or send it from your own account." */
export const orOwnAccount = (text: string) => `${text.replace(/\.$/, '')}, or send it from your own account.`

/** The sentence for a refusal on `network`. */
export function refusalText(r: Refusal, network: string, o: Options = {}): string {
  const again = retryText(r.retryAfter, o)
  switch (r.code) {
    case 'setup_daily_cap': return `Today’s free setups on ${network} are used up.${resetText(r, o)}`
    case 'setup_off': return `The relayer doesn’t set up wallets on ${network}.`
    case 'chain_not_served': return `The relayer doesn’t serve ${network} right now. ${again}`
    case 'setup_pending': return `Your last request was sent and isn’t confirmed yet. ${again}`
    case 'setup_overtaken': return `Another transaction changed your wallet first, so this one failed. ${again}`
    case 'removal_failed_often': return `Too many removals for this wallet failed today. ${again}`
    // the removal's screen always offers the own account (screens/devices.tsx)
    case 'removals_daily_cap': return `The relayer sends no more free key removals on ${network} today. ${orOwnAccount(again)}`
    // the other way is said where the screen offers it for the network (screens/change-words.tsx)
    case 'changes_daily_cap': return `The relayer sends no more free changes of recovery words on ${network} today. ${again}`
    case 'words_too_often': return `Your words were changed too often on ${network} today. ${again}`
    case 'setup_not_sent': return `The relayer couldn’t send your request. ${again}`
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

/** A first balance a new Safe's first setup brings: its amount in the token's smallest unit (USDC's
 * millionths, wei), and how many the relayer gives a UTC day and has left today. */
export interface Gift {
  amount: bigint
  perDay: number
  leftToday: number
}

/** A network's terms at the relayer (GET /, testnet mode). */
export interface RelayerTerms {
  served: boolean
  reason?: string
  /** free setups a day (UTC): absent where the relayer sets up none */
  setups?: { perDay: number; leftToday: number; resetsAt: string }
  /** what a new Safe's first setup brings: test USDC, and test ETH for its fees (the setup
   * transaction's value); each absent where the relayer gives none */
  grant?: { usdc?: Gift; eth?: Gift }
}

/** What a setup on `network` gets from the relayer today, in short lines. `open` is false where a
 * setup isn't expected to pass: then the first line says why. */
export function termsText(t: RelayerTerms, network: string, o: Options = {}): { open: boolean; lines: string[] } {
  if (!t.served) return { open: false, lines: [`The relayer doesn’t serve ${network} right now.`] }
  if (!t.setups) return { open: false, lines: [`The relayer doesn’t set up wallets on ${network}.`] }
  const { perDay, leftToday } = t.setups
  if (leftToday <= 0) return { open: false, lines: [refusalText({ status: 429, code: 'setup_daily_cap', extra: { resetsAt: t.setups.resetsAt } }, network, o)] }
  const lines = [`Setup is free: ${leftToday} of ${perDay} left today on ${network}.`]
  const { eth, usdc } = t.grant ?? {}
  const offered = [
    ...eth && eth.amount > 0n ? [{ ...eth, name: 'ETH', what: `${formatEther(eth.amount)} test ETH for fees` }] : [],
    ...usdc && usdc.amount > 0n ? [{ ...usdc, name: 'USDC', what: `${formatUnits(usdc.amount, 6)} test USDC` }] : [],
  ]
  const given = offered.filter(g => g.leftToday > 0)
  const out = offered.filter(g => g.leftToday <= 0)
  if (given.length) {
    const left = (g: Gift) => ` (${g.leftToday} left today)`
    lines.push(given.every(g => g.leftToday === given[0].leftToday)
      ? `A new wallet comes with ${given.map(g => g.what).join(' and ')}${left(given[0])}.`
      : `A new wallet comes with ${given.map(g => g.what + left(g)).join(' and ')}.`)
  }
  if (out.length) {
    const none = `No test ${out.map(g => g.name).join(' or ')} is left for new wallets today`
    lines.push(out.some(g => g.name === 'ETH') ? `${none}: the wallet needs ETH for its fees.` : `${none}.`)
  }
  return { open: true, lines }
}
