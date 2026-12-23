// The play page's states for the flat wallet's Activity (screens/wallet-shell.tsx, flatHistory): our
// Activity over a sample of what the wallet reads on Sepolia (lib/flat-home.ts, readFlatActivity),
// through the wallet's own reader and details (play/catalog.tsx, FLAT_LIST): a tester's first
// balances from the relayer's setup account, two payments, each with the relayer's fee, and a site's
// call that failed; the filter's tokens, a token's Activity, a row's details, a payment to your own
// signer contract, a transfer in not found, and a read that failed.
// Each starts from the sample's password and records with your wallet alone in the list.

import { type Hex, getAddress, keccak256, parseEther, parseUnits, slice, toBytes } from 'viem'
import type { ActivityAmount, ActivityEntry } from '../lib/activity'
import { chooseSafe } from '../lib/current'
import type { FlatActivity } from '../lib/flat-home'
import { addSafe } from '../lib/safe-list'
import type { FlatList } from '../screens/wallet-shell'
import type { State } from './states'
import { BOB, CAROL, CHAIN, OWNER, SITE_CONTRACT, USDC, WALLET, type World, password, sampleAccount, settings } from './world'

/** The flat wallet's read of its Activity on the play page, where a state set one; null elsewhere. */
export const FLAT_LIST: { read: FlatList | null } = { read: null }

const fixed = (label: string): Hex => keccak256(toBytes(`winterlock play, flat activity: ${label}`))
/** The relayer's setup account, which gives a new wallet its first balances (2 test USDC, and ETH). */
const SETUP = getAddress(slice(fixed('setup account'), 12))
const eth = (v: string): ActivityAmount => ({ value: parseEther(v), decimals: 18, symbol: 'ETH', token: null })
const usdc = (v: string): ActivityAmount => ({ value: parseUnits(v, 6), decimals: 6, symbol: 'USDC', token: USDC })
const HOUR = 3_600_000

/** What the wallet reads on Sepolia, newest first, as readFlatActivity gives it: a payment by its
 * SafeTx hash, the relayer's fee what else left; a transfer in by its transaction's hash and log
 * index; the transfers in read from the last 10,000 blocks, not from the wallet's first. */
export function flatSample(now = Date.now()): FlatActivity {
  const at = (hoursAgo: number) => now - hoursAgo * HOUR
  const paid = (label: string, d: Pick<ActivityEntry, 'kind' | 'amount' | 'party'>, hoursAgo: number, fee: string, ok = true): ActivityEntry => ({
    id: fixed(`${label} SafeTx`),
    ...d,
    at: at(hoursAgo),
    hash: fixed(`${label} transaction`),
    explorer: null,
    ok,
    ...(parseEther(fee) > 0n ? { moved: [{ ...eth(fee), way: 'out' as const, fee: true as const }] } : {}),
  })
  const got = (label: string, amount: ActivityAmount, log: number, hoursAgo: number): ActivityEntry => {
    const hash = fixed(`${label} transaction`)
    return { id: `${hash}:${log}`, kind: 'received', amount, party: SETUP, at: at(hoursAgo), hash, explorer: null, ok: true }
  }
  return {
    entries: [
      paid('to Bob', { kind: 'sent', amount: eth('0.0005'), party: BOB }, 0.5, '0.000041'),
      paid('to Carol', { kind: 'sent', amount: usdc('1'), party: CAROL }, 1.5, '0.000063'),
      paid('a site’s call', { kind: 'call', amount: null, party: SITE_CONTRACT }, 2, '0.000031', false),
      got('first USDC', usdc('2'), 7, 26),
      got('first ETH', eth('0.0025'), 3, 26.1),
    ],
    complete: false,
    blocks: 10_000n,
  }
}

/** The sample, its two payments never run: the first superseded, the second retired. */
const flatNever = (): FlatActivity => {
  const { entries, ...rest } = flatSample()
  const never = ({ moved: _, ...e }: ActivityEntry, instead: Hex | null): ActivityEntry => ({ ...e, hash: null, ok: false, never: { instead } })
  return { ...rest, entries: entries.map((e, i) => (i === 0 ? never(e, fixed('ran in its place')) : i === 1 ? never(e, null) : e)) }
}

/** The payment to Bob, as its row opens it; the site's call that failed; the first USDC, a transfer
 * in, as its row opens it. */
export const FLAT_SENT = (): string => flatSample().entries[0].id
const FLAT_FAILED = (): string => flatSample().entries[2].id
export const FLAT_RECEIVED = (): string => flatSample().entries[3].id

/** The wallet alone in the list, chosen; its Activity read as `read` gives it. */
const wallet = (read: FlatList) => async (db: IDBDatabase, w: World) => {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, WALLET)
  FLAT_LIST.read = read
}

async function shown(selector: string): Promise<HTMLElement> {
  for (let i = 0; i < 300; i++) {
    const el = document.querySelector<HTMLElement>(selector)
    if (el) return el
    await new Promise((r) => setTimeout(r, 50))
  }
  throw new Error(`play: ${selector} never showed`)
}

const sample: FlatList = async () => flatSample()
const HOME = `/safe/${CHAIN}/${WALLET}`
const details = (id: string) => `${HOME}/activity/tx/${encodeURIComponent(id)}`

export const FLAT_ACTIVITY_STATES: State[] = [
  {
    id: 'flat-activity',
    label: 'The flat wallet’s Activity on Sepolia, ours over what the wallet reads (#336): 0.0005 ETH to Bob and 1 USDC to Carol, each “+1” for the relayer’s fee in ETH; a site’s call that failed, still “+1” for the relayer’s fee; yesterday the first balances, 2 USDC and 0.0025 ETH from the relayer’s setup account. The filter’s funnel at the end of “Today” (two tokens moved: ETH and USDC; one network, so no network in it); under the list, the wallet’s line on the blocks its transfers in are read from. Every row opens its details',
    route: `${HOME}/activity`,
    seed: wallet(sample),
  },
  {
    id: 'flat-activity-menu',
    label: 'The same, the filter’s menu open: Token, All tokens, ETH, USDC; no Network group, as the flat wallet is on one network',
    route: `${HOME}/activity`,
    seed: wallet(sample),
    then: async () => (await shown('[data-testid="activity-filter-button"]')).click(),
  },
  {
    id: 'flat-activity-usdc',
    label: 'The flat wallet’s Activity filtered to USDC, as a token’s page opens it (/activity/<USDC>): 1 USDC to Carol and the first 2 USDC; the dot on the funnel',
    route: `${HOME}/activity/${USDC}`,
    seed: wallet(sample),
  },
  {
    id: 'flat-activity-detail-sent',
    label: 'A row of the flat wallet’s Activity opened: the payment of 0.0005 ETH to Bob, its details over the entry the list read (Send’s result opens the same, #333); “Network fee” 0.000041 ETH, what the wallet paid the relayer (#346)',
    route: details(FLAT_SENT()),
    seed: wallet(sample),
  },
  {
    id: 'flat-activity-detail-settling',
    label: 'The same payment in a block that isn’t final yet: Confirmed, “Final in a few minutes.” under it',
    route: details(FLAT_SENT()),
    seed: wallet(async () => {
      const { entries, ...rest } = flatSample()
      return { ...rest, entries: entries.map((e, i) => (i ? e : { ...e, settling: true as const })) }
    }),
  },
  {
    id: 'flat-activity-never',
    label: 'The flat wallet’s Activity with two payments that never ran (#382), each “Not sent”, its amount without a minus: one another transaction took the place of, and one whose signing keys were retired',
    route: `${HOME}/activity`,
    seed: wallet(async () => flatNever()),
  },
  {
    id: 'flat-activity-detail-superseded',
    label: 'The first of them opened: Not sent, why, and the hash of the transaction that ran in its place; no fee and no hash of its own',
    route: details(FLAT_SENT()),
    seed: wallet(async () => flatNever()),
  },
  {
    id: 'flat-activity-detail-retired',
    label: 'The second of them opened: Not sent and why; no transaction to show',
    route: details(flatSample().entries[1].id),
    seed: wallet(async () => flatNever()),
  },
  {
    id: 'flat-activity-detail-failed',
    label: 'The site’s call that failed, opened: Failed and why; “Network fee” 0.000031 ETH, which the wallet still paid; nothing under “Also moved” (#346)',
    route: details(FLAT_FAILED()),
    seed: wallet(sample),
  },
  {
    id: 'flat-activity-signer',
    label: 'The flat wallet’s Activity with a payment of 1 USDC to your own Winterlock signer contract, named “Your signer”: it isn’t your wallet',
    route: `${HOME}/activity`,
    seed: wallet(async () => {
      const s = flatSample()
      return { ...s, entries: s.entries.map((e, i) => (i === 1 ? { ...e, party: OWNER } : e)) }
    }),
  },
  {
    id: 'flat-activity-detail-received',
    label: 'A transfer in opened: the first 2 USDC from the relayer’s setup account, by its transaction’s hash and log index',
    route: details(FLAT_RECEIVED()),
    seed: wallet(sample),
  },
  {
    id: 'flat-activity-detail-missing',
    label: 'A transfer in opened that the last 10,000 blocks don’t hold: “We couldn’t find this transfer.”, how far back it looked behind “Why?”, and Try again',
    route: details(`${fixed('an older transfer')}:0`),
    seed: wallet(sample),
  },
  {
    id: 'flat-activity-empty',
    label: 'A new wallet’s Activity before anything came in: Nothing yet, and the wallet’s line on the blocks read',
    route: `${HOME}/activity`,
    seed: wallet(async () => ({ entries: [], complete: false, blocks: 10_000n })),
  },
  {
    id: 'flat-activity-down',
    label: 'The flat wallet’s Activity where the network’s RPC didn’t answer: its words as the wallet reads them, and Try again',
    route: `${HOME}/activity`,
    seed: wallet(async () => {
      throw new Error('HTTP request failed.')
    }),
  },
]
