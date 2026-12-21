// A site's transaction the wallet's ETH doesn't cover with the relayer's fee (lib/flat-dapps.ts):
// the relayer refuses its quote in words alone (400, no code), or its quote shows it, and quoteFlat
// refuses it as LowEth (lib/flat-relay.ts); the page hears one plain sentence while the review says
// what the wallet holds and what the transaction sends, and the fee where a quote gave it; any
// other refusal as before. The wallet's reads and the review are stand-ins here.
import { getAddress, parseEther, zeroHash } from 'viem'
import { beforeEach, expect, it, vi } from 'vitest'
import { type FlatAccount, type Local } from '../src/lib/flat-owner'
import { LOW_ETH, LowEth, RelayError, relayerLowEth } from '../src/lib/flat-relay'

const review = vi.hoisted(() => ({ fails: undefined as unknown }))
vi.mock('../src/lib/sealed', async (real) => ({ ...(await real<object>()), assertUnlocked: () => {} }))
vi.mock('../src/lib/flat-owner', async (real) => ({
  ...(await real<object>()),
  requireNextPayment: async () => {},
  readFlat: async () => wallet,
}))
vi.mock('../src/lib/flat-transfer', async (real) => ({
  ...(await real<object>()),
  reviewCall: async () => { throw review.fails },
}))

const { flatDapps, lowEth } = await import('../src/lib/flat-dapps')
const { SITE_TX } = await import('../src/lib/flat-site-tx')

const ORIGIN = 'http://localhost:5197'
const ROUTER = getAddress('0x3bfa4769fb09eefc5a80d6e87c3b9c650f7ae48e')
const wallet: FlatAccount = {
  owner: getAddress('0x0000000000000000000000000000000000004321'),
  safe: getAddress('0x0000000000000000000000000000000000001234'),
  registration: zeroHash, balance: parseEther('0.0025'), nonce: 0n,
}
const WORDS = 'the Safe holds too little ETH to pay for this transaction and what it sends'
const GENERIC = 'The wallet could not check this transaction. See the wallet for details.'
const refused = (said?: string, code?: string, status = 400) => new RelayError(status, `The relayer can’t take this request (${said}).`, code, undefined, said)

beforeEach(() => { review.fails = undefined })

/** A connected page's swap of `value`: what the page hears, and what the wallet's review shows. */
async function swap(value: bigint) {
  let ask: { refused?: string; approve(): Promise<void> } | undefined
  const site = flatDapps({ db: {} as IDBDatabase, core: {} as never }, { chain: 31337 } as Local, wallet, (a) => { ask = a })
  const connect = site.answer(ORIGIN, 1, 'eth_requestAccounts', [])
  await ask!.approve()
  expect(await connect).toEqual([wallet.safe])
  const sent = site.answer(ORIGIN, 1, 'eth_sendTransaction', [{ from: wallet.safe, to: ROUTER, value: `0x${value.toString(16)}`, data: '0x04e45aaf' }])
  const heard = await sent.then(() => undefined, (e) => site.error(e))
  return { heard, review: ask?.refused }
}

it('the relayer’s refusal for too little ETH: the page hears one plain sentence, the review it and the amounts', async () => {
  // as quoteFlat refuses where the relayer refused the quote: no fee to name
  review.fails = new LowEth(wallet.balance, parseEther('0.002'))
  const { heard, review: shown } = await swap(parseEther('0.002'))
  expect(heard).toEqual({ code: SITE_TX.refused, message: 'Your wallet needs more ETH to pay the fee for this transaction.' })
  expect(shown).toBe('Your wallet needs more ETH to pay the fee for this transaction. It holds 0.0025 ETH, and this transaction sends 0.002 ETH.')
  // and where its quote showed it: the fee too
  review.fails = new LowEth(wallet.balance, parseEther('0.002'), 712_345_678_901_234n)
  const quoted = await swap(parseEther('0.002'))
  expect(quoted.heard).toEqual({ code: SITE_TX.refused, message: LOW_ETH.said })
  expect(quoted.review).toBe('Your wallet needs more ETH to pay the fee for this transaction. It holds 0.0025 ETH, and this transaction sends 0.002 ETH; the fee is up to 0.000713 ETH.')
})

it('any other refusal as before: the generic line on the page and in the review', async () => {
  for (const fails of [refused('the Safe holds too little USDC or ETH to pay for this transaction and what it sends'), refused(WORDS, 'queue_full'), refused(WORDS, undefined, 422), new TypeError('fetch failed')]) {
    review.fails = fails
    const { heard, review: shown } = await swap(parseEther('0.002'))
    expect(heard).toEqual({ code: SITE_TX.refused, message: GENERIC })
    expect(shown).toBe(GENERIC)
  }
})

it('matches the relayer’s words narrowly, by its own words, not the wallet’s line for them', () => {
  expect(relayerLowEth(refused(WORDS))).toBe(true)
  expect(relayerLowEth(refused(WORDS + '.'))).toBe(true)
  expect(relayerLowEth(refused('The Safe holds too little ETH to pay for this transaction and what it sends'))).toBe(true)
  for (const e of [refused(), refused(WORDS, 'x'), refused(WORDS, undefined, 503), refused('the Safe holds too little USDC to pay for this transaction and what it sends'),
    refused(`${WORDS}, and more`), new RelayError(400, `The relayer can’t take this request (${WORDS}).`), new Error(WORDS)])
    expect(relayerLowEth(e)).toBe(false)
})

it('the review’s amounts: the fee where a quote gave it, and no amount sent for a token payment', () => {
  const holds = parseEther('0.0025')
  expect(LOW_ETH.amounts(holds, parseEther('0.002'))).toBe('It holds 0.0025 ETH, and this transaction sends 0.002 ETH.')
  expect(LOW_ETH.amounts(holds, parseEther('0.002'), 712_345_678_901_234n)).toBe('It holds 0.0025 ETH, and this transaction sends 0.002 ETH; the fee is up to 0.000713 ETH.')
  expect(LOW_ETH.amounts(parseEther('0.0001'), 0n, parseEther('0.0003'))).toBe('It holds 0.0001 ETH; the fee is up to 0.0003 ETH.')
  const e = lowEth(holds, 0n)
  expect([e.code, e.message, e.review]).toEqual([SITE_TX.refused, LOW_ETH.said, `${LOW_ETH.said} It holds 0.0025 ETH.`])
})
