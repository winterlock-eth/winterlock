import { readFileSync } from 'node:fs'
import { runInNewContext } from 'node:vm'
import { test } from 'node:test'
import assert from 'node:assert/strict'

// The page's script is a classic script: run it as the wallet page's test does and collect what
// it exports for tests. With no document it stops before it touches a page.
const script = readFileSync(new URL('canary.js', import.meta.url), 'utf8')
const fixture = { exports: {} }
runInNewContext(script, { module: fixture }, { filename: 'canary.js' })
const { API, STALE_MINUTES, units, btcShort, ethShort, usdWords, minute, ageWords, explorer, recent, listRows, view } = fixture.exports
const page = readFileSync(new URL('index.html', import.meta.url), 'utf8')
// What the script returns was made in another context: compare it as plain data.
const plain = (value) => JSON.parse(JSON.stringify(value))

const A1 = '1BoatSLRHtKNngkdXEeobR76b53LETtpyT'
const A2 = '3J98t1WpEZ73CNmQviecrnyiWrnqRhWNLy'
const A3 = '1dice8EMZmqKvrGE4Qc9bUFf9PX3xaYDp'
const TAPROOT = 'bc1p5cyxnuxmeuwuvkwfem96lqzszd02n6xdcjrs20cac6yqjjwudpxqkedrcr'
const E1 = '0x' + '1'.repeat(40)
const E2 = '0x' + '2'.repeat(40)
const TX_A = 'a'.repeat(64)
const TX_B = 'b'.repeat(64)
const TX_E = '0x' + 'e'.repeat(64)
const AT = Date.parse('2027-01-03T12:10:00Z')

// The API's status file, as the watcher writes it, with made-up numbers.
function status() {
  return {
    version: 1, generated: '2027-01-03T12:05:00Z', healthy: true, state: 'collecting baseline', baseline: { complete_days: 2, of: 14 },
    watched: {
      wallets: 396, bitcoin: { wallets: 197, btc: '268532.33579851', usd: 13204000000 }, ethereum: { wallets: 199, eth: '3896985.387355461599018259', usd: 6163000000 },
      usd: 19367000000, prices: { btc_usd: 49170, eth_usd: 1581.56, time: '2027-01-03T11:55:02Z', sources: ['one', 'two'] },
    },
    bitcoin: {
      healthy: true,
      list: {
        fixed_at_block: 982470, fixed_at: '2026-12-31T13:33:05Z', rule: { largest: 200, public_key_on_chain: true, no_spend_for_at_least_years: 3 },
        wallets_when_fixed: 200, btc_when_fixed: '289650.93047745', smallest_btc: '366.97009745', largest_btc: '31643.40240381', candidates_floor_btc: '250',
        removed_because_not_dormant: 1, earlier_spends_checked_from_block: 868223,
      },
      read_up_to_block: 982900, read_up_to_time: '2027-01-03T11:48:10Z', blocks_read_since_list: 430, on_list_now: 197, moved_since_list: 2,
      moved_btc_since_list: '90.5', moves_withdrawn: 1,
      off_list: [
        { address: A1, reason: 'moved', transaction: TX_A, block: 982800, time: '2027-01-02T09:30:00Z' },
        { address: A2, reason: 'moved', transaction: TX_A, block: 982800, time: '2027-01-02T09:30:00Z' },
        { address: A3, reason: 'not dormant when listed', spent_in_block: 950007, transaction: 'c'.repeat(64) },
      ],
    },
    ethereum: {
      healthy: true,
      list: {
        fixed_at_block: 26750949, fixed_at: '2026-12-31T14:46:47Z', rule: { largest: 200, public_key_on_chain: true, no_transaction_sent_for_at_least_years: 3 },
        wallets_when_fixed: 200, eth_when_fixed: '4341017.434277922292956285', smallest_eth: '3814.99915', largest_eth: '450118.335331443169071082',
        candidates: 12687, candidates_floor_eth: 400, no_transaction_sent_since_block: 18913263,
      },
      read_up_to_block: 26772000, read_up_to_time: '2027-01-03T11:50:11Z', readings_since_list: 421, on_list_now: 199, moved_since_list: 1,
      moved_eth_since_list: '1.5', nodes: ['node.one', 'node.two', 'node.three'],
      off_list: [{ address: E1, reason: 'moved', transaction: TX_E, block: 26760000, time: '2027-01-03T10:00:00Z' }],
    },
  }
}

// The API's file of moves, newest first. The last move was withdrawn by a correction.
function events() {
  return {
    version: 1,
    events: [
      { network: 'ethereum', address: E1, transaction: TX_E, time: '2027-01-03T10:00:00Z', moved_eth: '1.5' },
      { network: 'bitcoin', address: A1, transaction: TX_A, time: '2027-01-02T09:30:00Z', moved_btc: '60' },
      { network: 'bitcoin', address: A2, transaction: TX_A, time: '2027-01-02T09:30:00Z', moved_btc: '30.5' },
      { network: 'bitcoin', address: A3, transaction: TX_B, time: '2027-01-01T09:30:00Z', moved_btc: '7' },
    ],
    corrections: [{ network: 'bitcoin', address: A3, transaction: TX_B, withdrawn: '2027-01-02T00:00:00Z', reason: 'made up' }],
  }
}

test('amounts are read exactly and written for people', () => {
  assert.equal(units('289650.93047745', 8), 28965093047745n)
  assert.equal(units('250', 8), 25000000000n)
  assert.equal(units('4341017.434277922292956285', 18), 4341017434277922292956285n)
  for (const bad of ['', '1e5', '-3', '1.', '.5', '1,000', '0.123456789', null, 5]) assert.throws(() => units(bad, 8))
  assert.equal(btcShort(units('289650.93047745', 8)), '289,651')
  assert.equal(btcShort(units('36.5', 8)), '36.5')
  assert.equal(btcShort(units('0.00012', 8)), '0.00012')
  assert.equal(btcShort(0n), '0')
  assert.equal(ethShort(units('3814.99915', 18)), '3,815')
  assert.equal(ethShort(units('1.23456789', 18)), '1.2346')
  assert.equal(ethShort(0n), '0')
  assert.equal(usdWords(21158000000), '$21.2 billion')
  assert.equal(usdWords(21000000000), '$21.0 billion')
  assert.equal(usdWords(999400000), '$999 million')
  assert.throws(() => usdWords('21158000000'))
  assert.equal(minute('2026-12-31T16:37:34Z'), '2026-12-31 16:37')
  for (const bad of ['2026-12-31', '2026-12-31T16:37:34+01:00', '<b>', undefined]) assert.throws(() => minute(bad))
  assert.equal(ageWords(1), '1 minute')
  assert.equal(ageWords(119), '119 minutes')
  assert.equal(ageWords(180), '3 hours')
  assert.equal(ageWords(3 * 1440), '3 days')
})

test('a link is made only for a value of the expected form', () => {
  assert.equal(explorer('bitcoin', 'tx', TX_A), 'https://mempool.space/tx/' + TX_A)
  assert.equal(explorer('bitcoin', 'address', TAPROOT), 'https://mempool.space/address/' + TAPROOT)
  assert.equal(explorer('ethereum', 'tx', TX_E), 'https://eth.blockscout.com/tx/' + TX_E)
  assert.equal(explorer('ethereum', 'address', E1), 'https://eth.blockscout.com/address/' + E1)
  for (const bad of [TX_A + '/../x', 'javascript:alert(1)', TX_A.toUpperCase(), '', null, TX_E]) assert.equal(explorer('bitcoin', 'tx', bad), null)
  assert.equal(explorer('ethereum', 'address', A1), null)
  assert.equal(explorer('litecoin', 'tx', TX_A), null)
})

test('the page shows what the API says', () => {
  const v = plain(view(status(), events(), AT))
  assert.equal(v.fields['figure.number'], '$19.4 billion')
  assert.equal(v.fields['figure.claim'], 'is being watched: 268,532 BTC and 3,896,985 ETH in 396 wallets.')
  assert.equal(v.fields['figure.prices'], 'Prices of 2027-01-03 11:55 UTC: one bitcoin $49,170, one ether $1,582.')
  assert.equal(v.fields.state, 'Collecting baseline: 2 of 14 complete days')
  assert.equal(v.fields.generated, '2027-01-03 12:05 UTC')
  assert.equal(v.fields.years, '3')
  assert.deepEqual(Object.fromEntries(Object.entries(v.fields).filter(([k]) => k.startsWith('bitcoin.'))), {
    'bitcoin.health': 'up to date', 'bitcoin.read_block': '982,900', 'bitcoin.read_time': '2027-01-03 11:48 UTC', 'bitcoin.on_list': '197',
    'bitcoin.moved': '2', 'bitcoin.moved_amount': '90.5 BTC', 'bitcoin.top': '200', 'bitcoin.list_block': '982,470', 'bitcoin.list_date': '2026-12-31',
    'bitcoin.fixed': '200', 'bitcoin.total': '289,651', 'bitcoin.largest': '31,643', 'bitcoin.smallest': '367', 'bitcoin.blocks_read': '430',
    'bitcoin.removed': '1', 'bitcoin.checked_from': '868,223',
  })
  assert.deepEqual(Object.fromEntries(Object.entries(v.fields).filter(([k]) => k.startsWith('ethereum.'))), {
    'ethereum.health': 'up to date', 'ethereum.read_block': '26,772,000', 'ethereum.read_time': '2027-01-03 11:50 UTC', 'ethereum.on_list': '199',
    'ethereum.moved': '1', 'ethereum.moved_amount': '1.5 ETH', 'ethereum.top': '200', 'ethereum.list_block': '26,750,949', 'ethereum.list_date': '2026-12-31',
    'ethereum.fixed': '200', 'ethereum.total': '4,341,017', 'ethereum.largest': '450,118', 'ethereum.smallest': '3,815', 'ethereum.readings': '421 times',
  })
  assert.deepEqual(v.flags, {
    loading: false, failed: false, ready: true, stale: false, priced: true, bitcoin_ok: true, bitcoin_bad: false, ethereum_ok: true, ethereum_bad: false,
    behind: false, moves: true, no_moves: false,
  })
})

test('old data is called old, and a watcher that is behind is shown as behind', () => {
  const fresh = Date.parse('2027-01-03T12:05:00Z')
  assert.equal(view(status(), events(), fresh + (STALE_MINUTES - 1) * 60000).flags.stale, false)
  const old = view(status(), events(), fresh + STALE_MINUTES * 60000)
  assert.equal(old.flags.stale, true)
  assert.equal(old.fields.age, '30 minutes')
  assert.equal(view(status(), events(), fresh + 5 * 3600000).fields.age, '5 hours')
  // A file that says it is from the future, by this device's clock, is not called old.
  assert.equal(view(status(), events(), fresh - 3600000).flags.stale, false)

  const behind = status()
  behind.ethereum.healthy = false
  const b = view(behind, events(), AT).flags
  assert.deepEqual([b.bitcoin_ok, b.bitcoin_bad, b.ethereum_ok, b.ethereum_bad, b.behind], [true, false, false, true, true])
  // Only a plain true counts as up to date.
  const odd = status()
  odd.bitcoin.healthy = 'yes'
  assert.equal(view(odd, events(), AT).flags.bitcoin_bad, true)
})

test('without a price the figure is the count of wallets', () => {
  const s = status()
  delete s.watched.usd
  delete s.watched.prices
  const v = view(s, events(), AT)
  assert.equal(v.fields['figure.number'], '396')
  assert.equal(v.fields['figure.claim'], 'wallets are being watched: 268,532 BTC and 3,896,985 ETH. No current price in dollars is at hand.')
  assert.equal(v.fields['figure.prices'], '')
  assert.equal(v.flags.priced, false)
})

test('data the page cannot read gives no numbers', () => {
  assert.throws(() => view(null, events(), AT))
  assert.throws(() => view({ ...status(), version: 2 }, events(), AT))
  assert.throws(() => view(status(), { ...events(), version: 2 }, AT))
  for (const cut of [(s) => delete s.ethereum, (s) => delete s.watched, (s) => { s.bitcoin.read_up_to_block = '982900' }, (s) => { s.generated = 'soon' },
    (s) => { s.bitcoin.list.btc_when_fixed = '1e9' }, (s) => { s.ethereum.list.fixed_at = '<img src=x>' }]) {
    const s = status()
    cut(s)
    assert.throws(() => view(s, events(), AT))
  }
})

test('the newest moves: one row for each transaction, withdrawn moves left out', () => {
  assert.deepEqual(plain(recent(events())), [
    { time: '2027-01-03 10:00', chain: 'Ethereum', wallets: '1', amount: '1.5 ETH', tx: '0xeeeeeeeeeeee…', href: 'https://eth.blockscout.com/tx/' + TX_E },
    { time: '2027-01-02 09:30', chain: 'Bitcoin', wallets: '2', amount: '90.5 BTC', tx: 'aaaaaaaaaaaa…', href: 'https://mempool.space/tx/' + TX_A },
  ])
  assert.deepEqual(plain(recent({ version: 1, events: [], corrections: [] })), [])
  const many = { version: 1, corrections: [], events: Array.from({ length: 40 }, (_, i) => (
    { network: 'bitcoin', address: A1, transaction: i.toString(16).padStart(64, '0'), time: '2027-01-02T09:30:00Z', moved_btc: '1' })) }
  assert.equal(recent(many).length, 15)
  // A transaction id of another form is shown as text, without a link. A chain the page does not know is left out.
  const odd = { version: 1, corrections: [], events: [
    { network: 'bitcoin', address: A1, transaction: 'javascript:alert(1)', time: '2027-01-02T09:30:00Z', moved_btc: '1' },
    { network: 'dogecoin', address: 'D1', transaction: TX_A, time: '2027-01-02T09:30:00Z', moved_doge: '1' },
  ] }
  assert.deepEqual(plain(recent(odd)), [{ time: '2027-01-02 09:30', chain: 'Bitcoin', wallets: '1', amount: '1 BTC', tx: 'javascript:a…', href: null }])
})

test('the lists: the file as it was fixed, and who has left since', () => {
  const s = status()
  const bitcoin = { version: 1, network: 'bitcoin', wallets: [
    { rank: 1, address: A1, balance_btc: '31643.40240381', never_spent: false, last_spend: '2019-05-01', key_public_since: '2013-02-02' },
    { rank: 2, address: A3, balance_btc: '8000', never_spent: false, last_spend: null, key_public_since: '2012-01-01' },
    { rank: 3, address: TAPROOT, balance_btc: '0.5', never_spent: true, last_spend: null, key_public_since: null },
    { rank: 1000, address: '<script>', balance_btc: '1', never_spent: true, last_spend: null, key_public_since: null },
  ] }
  const rows = plain(listRows('bitcoin', bitcoin, s.bitcoin.off_list))
  assert.deepEqual(rows[0], {
    rank: '1', address: A1, shown: A1, href: 'https://mempool.space/address/' + A1, amount: '31,643', last: '2019-05-01', key: '2013-02-02',
    now: { text: 'moved 2027-01-02', href: 'https://mempool.space/tx/' + TX_A },
  })
  assert.deepEqual([rows[1].last, rows[1].now], ['over 3 years ago', { text: 'taken off the list', href: null }])
  assert.deepEqual([rows[2].last, rows[2].key, rows[2].amount, rows[2].now], ['never', 'since first receipt', '0.5', { text: 'on the list', href: null }])
  assert.equal(rows[2].shown, TAPROOT.slice(0, 22) + '…' + TAPROOT.slice(-12))
  assert.deepEqual([rows[3].rank, rows[3].shown, rows[3].href], ['1,000', '<script>', null])

  const ethereum = { version: 1, network: 'ethereum', wallets: [
    { rank: 1, address: E1, balance_eth: '450118.335331443169071082', last_transaction: '2019-02-21', key_public_since: '2017-06-01' },
    { rank: 2, address: E2, balance_eth: '3814.99915', last_transaction: '2022-11-21', key_public_since: '2022-11-21' },
  ] }
  assert.deepEqual(plain(listRows('ethereum', ethereum, s.ethereum.off_list)), [
    { rank: '1', address: E1, shown: E1, href: 'https://eth.blockscout.com/address/' + E1, amount: '450,118', last: '2019-02-21', key: '2017-06-01',
      now: { text: 'moved 2027-01-03', href: 'https://eth.blockscout.com/tx/' + TX_E } },
    { rank: '2', address: E2, shown: E2, href: 'https://eth.blockscout.com/address/' + E2, amount: '3,815', last: '2022-11-21', key: '2022-11-21',
      now: { text: 'on the list', href: null } },
  ])
})

test('the page and its script name the same fields and flags', () => {
  const v = view(status(), events(), AT)
  const fields = [...page.matchAll(/data-canary="([^"]+)"/g)].map((m) => m[1])
  assert.ok(fields.length > 30)
  for (const name of fields) assert.ok(name in v.fields, `the page asks for "${name}", which the script does not make`)
  const flags = [...page.matchAll(/data-canary-show="([^"]+)"/g)].map((m) => m[1])
  for (const name of flags) assert.ok(name in v.flags, `the page shows on "${name}", which the script does not set`)
  for (const name of ['loading', 'failed', 'ready', 'stale', 'behind']) assert.ok(flags.includes(name), `no element for "${name}"`)
  for (const chain of ['bitcoin', 'ethereum']) {
    assert.ok(page.includes(`data-canary-list="${chain}"`) && page.includes(`data-canary-rows="${chain}"`), `no list for ${chain}`)
  }
  assert.ok(page.includes('data-canary-moves'))
})

test('the page loads its numbers from the canary’s server and says so', () => {
  assert.equal(API, 'https://canary.winterlock.app')
  // Every link to the canary's files is a full address: on this site a relative one would lead nowhere.
  const links = [...page.matchAll(/href="([^"]*)"/g)].map((m) => m[1])
  const files = links.filter((l) => /feed\.xml|events\.(xml|json)|status\.json|method\.html|-list-1\./.test(l))
  assert.ok(files.length >= 9)
  for (const l of files) assert.ok(l.startsWith(API + '/'), l)
  assert.ok(page.includes('This page loads the canary’s numbers from canary.winterlock.app'))
  assert.ok(!page.includes('This page loads nothing from other servers'))
  // The script's address is fixed in the script: nothing in the page's own address can change it.
  assert.ok(!/location\.(search|hash|href)|URLSearchParams/.test(script))
  // Everything from the API goes in as text.
  assert.ok(!/innerHTML|insertAdjacentHTML|document\.write/.test(script))
})
