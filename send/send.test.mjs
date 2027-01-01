import { readFileSync } from 'node:fs'
import { runInNewContext } from 'node:vm'
import { test } from 'node:test'
import assert from 'node:assert/strict'

// The sending page's script is a classic script: run without a document it only hands out its
// pure part; run with a stand-in document, made from the page's own markup, it is the page. The
// calls it reads here are in fixtures.json, which app/test/send-page.test.ts makes with the
// wallet's own encoders and checks on every run of the app's tests.
const script = readFileSync(new URL('send.js', import.meta.url), 'utf8')
const html = readFileSync(new URL('index.html', import.meta.url), 'utf8')
const { chain: CHAIN, cases } = JSON.parse(readFileSync(new URL('fixtures.json', import.meta.url), 'utf8'))
const fixture = { exports: {} }
runInNewContext(script, { module: fixture }, { filename: 'send.js' })
const { parseInput, describe, checkTarget, checkSender, untilWords, walletError, networkName, eth, Refused, SAFE_PROXIES, SAFE_SINGLETONS, SIGNER_PREFIX, BATCHER } = fixture.exports
/** Safe's proxies by release, and the proxy a Winterlock wallet's own Safe has. */
const PROXY = Object.fromEntries(Object.entries(SAFE_PROXIES).map(([code, version]) => [version, code]))
const SAFE_PROXY_CODE = PROXY['1.4.1']
// What the script returns was made in another context: compare it as plain data.
const plain = (value) => JSON.parse(JSON.stringify(value, (_, v) => (typeof v === 'bigint' ? String(v) : v)))
const refuses = (f, words) => assert.throws(f, (e) => e instanceof Refused && words.test(e.message), String(words))

const SAFE = '0x5afe00000000000000000000000000000000cafe'
const MEMBER = '0x3e3be50000000000000000000000000000000001'
const OTHER_MEMBER = '0x3e3be50000000000000000000000000000000002'
const TO = '0x2222222222222222222222222222222222222222'
const RECEIVER = '0xfee0000000000000000000000000000000000003'
const USDC = '0x036cbd53842c5426634e7929541ec2318f3dcf7e'
const NEW_OWNER = '0x4e40000000000000000000000000000000000004'
const OTHER = '0x0dd0000000000000000000000000000000000005'
const SINGLETON_SLOT = '0x00000000000000000000000029fcb43b46531bca003ddc8fcb67ffe91900c762'
const SIGNER_CODE = SIGNER_PREFIX + '77'.repeat(32)
const DEADLINE = 1_800_000_000
const ACCOUNT = '0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'
const HASH = '0x' + 'cd'.repeat(32)

const callOf = (name) => ({ chain: CHAIN, to: cases[name].to.toLowerCase(), data: cases[name].data })
const read = (name) => plain(describe(callOf(name)))
const link = (name, chain = CHAIN) => `#c=${chain}&to=${cases[name].to}&data=${cases[name].data}`
const json = (name, more = {}) => JSON.stringify({ chainId: CHAIN, to: cases[name].to, value: '0', data: cases[name].data, ...more })

test('reads a call from a link, from its fragment alone, and from a wallet’s or a tool’s text', () => {
  const want = callOf('payOwn')
  assert.deepEqual(plain(parseInput(link('payOwn'))), want)
  assert.deepEqual(plain(parseInput(`https://gateway.example/ipfs/bafy/send/${link('payOwn')}`)), want)
  assert.deepEqual(plain(parseInput(link('payOwn').slice(1))), want)
  assert.deepEqual(plain(parseInput(`  ${json('payOwn')}\n`)), want)
  // a tool may write the network's number as a number, as text, or in hex, and leave the value out
  assert.deepEqual(plain(parseInput(JSON.stringify({ chainId: '0x14a34', to: cases.payOwn.to, data: cases.payOwn.data }))), want)
  assert.deepEqual(plain(parseInput(JSON.stringify({ chainId: String(CHAIN), to: cases.payOwn.to, value: '0x0', data: cases.payOwn.data }))), want)
})

test('refuses what is no call, what carries ETH from the sender, and what can’t be told apart', () => {
  refuses(() => parseInput(''), /Nothing to read yet/)
  refuses(() => parseInput('hello'), /no transaction/)
  refuses(() => parseInput(cases.payOwn.data), /no transaction/)
  refuses(() => parseInput('{"chainId": 1, "to": "0x'), /cut off or changed/)
  refuses(() => parseInput('[1]'), /no transaction/)
  refuses(() => parseInput(json('payOwn', { value: '1' })), /carries ETH from the sending account/)
  refuses(() => parseInput(json('payOwn', { value: '0x01' })), /carries ETH/)
  refuses(() => parseInput(`${link('payOwn')}&value=5`), /carries ETH/)
  refuses(() => parseInput(json('payOwn', { chainId: undefined })), /chain id/)
  refuses(() => parseInput(json('payOwn', { chainId: 0 })), /chain id/)
  refuses(() => parseInput(json('payOwn', { chainId: 1.5 })), /chain id/)
  refuses(() => parseInput(json('payOwn', { to: '0x1234' })), /target address/)
  refuses(() => parseInput(json('payOwn', { data: '0x123' })), /data can’t be read/)
  refuses(() => parseInput(json('payOwn', { data: 'abcd' })), /data can’t be read/)
  refuses(() => parseInput(json('payOwn', { data: '0x' })), /data can’t be read/)
  refuses(() => parseInput(json('payOwn', { data: '0x' + '00'.repeat(131073) })), /larger than a network takes/)
  // a link that names a part twice: which one would be sent?
  refuses(() => parseInput(`${link('payOwn')}&to=${OTHER}`), /names a part twice/)
})

test('a payment: what the Safe pays, and the fee it was signed with', () => {
  assert.deepEqual(read('payOwn'), {
    kind: 'safe', target: SAFE, targets: [{ address: SAFE, is: 'safe' }],
    lines: [{ text: `The Safe pays 0.0001 ETH to ${TO}.` }], fee: null, deadline: null,
  })
  const relayed = read('payRelayed')
  assert.deepEqual(relayed.lines, [{ text: `The Safe pays 0.0001 ETH to ${TO}.` }])
  assert.equal(relayed.fee.text, `The Safe pays a fee of up to 0.0000000000001 ETH to ${RECEIVER}, as it was signed, whoever sends it.`)
  assert.deepEqual(read('cancel').lines, [{ text: 'A cancellation: it uses up the Safe’s next transaction number and does nothing else.' }])
  assert.deepEqual(read('token').lines, [{ text: `The Safe sends tokens of the contract ${USDC} to ${TO}: 1000000 of the token’s smallest unit.` }])
  assert.deepEqual(read('call').lines, [{ text: `The Safe calls the contract ${OTHER} with 5 bytes of data (0xdeadbeef), and sends 0.000000000000000005 ETH with the call.` }])
})

test('a Safe’s batch: each call in words; another contract’s code run as the Safe: said first, as a warning', () => {
  assert.deepEqual(read('safeBatch').lines, [
    { text: `Call 1 of 2: The Safe pays 0.0001 ETH to ${TO}.` },
    { text: `Call 2 of 2: The Safe sends tokens of the contract ${USDC} to ${TO}: 1000000 of the token’s smallest unit.` },
  ])
  const delegate = read('delegate').lines
  assert.equal(delegate.length, 2)
  assert.deepEqual(delegate[0], { warn: true, text: 'It runs another contract’s code as the Safe itself (a delegate call). That code can do anything the Safe can.' })
  assert.match(delegate[1].text, new RegExp(`^The Safe calls the contract ${OTHER} with 4 bytes`))
})

test('a change of who controls the Safe: which owner leaves and which comes, as a warning', () => {
  assert.deepEqual(read('swapOwner').lines, [{ warn: true, text: `It changes who controls the Safe: the owner ${MEMBER} leaves, and ${NEW_OWNER} becomes an owner.` }])
  assert.deepEqual(read('addOwner').lines, [{ warn: true, text: `It changes who controls the Safe: ${NEW_OWNER} becomes an owner, and 2 of the owners must sign from then on.` }])
  assert.deepEqual(read('removeOwner').lines, [{ warn: true, text: `It changes who controls the Safe: the owner ${MEMBER} leaves, and 1 of the owners must sign from then on.` }])
  assert.deepEqual(read('changeThreshold').lines, [{ warn: true, text: 'It changes how many owners must sign for the Safe: 2 from then on.' }])
  // a call to the Safe itself that the page can't read is never shown as harmless
  assert.deepEqual(read('safeItself').lines, [{ warn: true, text: 'It calls the Safe itself, which can change who controls it. This page can’t read the call (0xe19a9dd9).' }])
})

test('a signer contract’s management calls: what they do, and until when their signature counts', () => {
  assert.deepEqual(read('editAdd'), {
    kind: 'signer', target: MEMBER, targets: [{ address: MEMBER, is: 'signer' }],
    lines: [{ text: `It puts a key in row 2 of group 1 of this signer contract, for the Safe ${SAFE}.` }], fee: null, deadline: DEADLINE,
  })
  assert.deepEqual(read('editRemove').lines, [{ text: 'It removes the key in row 2 of group 1 of this signer contract.' }])
  assert.deepEqual(read('retireGroup').lines, [{ text: 'It ends every key in group 2 of this signer contract.' }])
  assert.equal(read('retireGroup').deadline, DEADLINE)
})

test('a batch of management calls through Safe’s batch contract: every part, every target, the earliest deadline', () => {
  assert.deepEqual(read('batch'), {
    kind: 'batch', target: BATCHER, targets: [{ address: BATCHER, is: 'batcher' }, { address: MEMBER, is: 'signer' }],
    lines: [{ text: 'It puts a key in row 0 of group 1 of this signer contract, for the Safe ' + SAFE + '.' }, { text: 'It ends every key in group 2 of this signer contract.' }],
    fee: null, deadline: DEADLINE - 600,
  })
  const two = read('batchTwoMembers')
  assert.deepEqual(two.targets, [{ address: BATCHER, is: 'batcher' }, { address: MEMBER, is: 'signer' }, { address: OTHER_MEMBER, is: 'signer' }])
  assert.deepEqual(two.lines, [{ text: `It ends every key in group 2 of this signer contract (${MEMBER}).` }, { text: `It ends every key in group 3 of this signer contract (${OTHER_MEMBER}).` }])
  refuses(() => describe(callOf('batchWithValue')), /moves ETH or runs another contract’s code/)
  refuses(() => describe(callOf('batchOfOther')), /only management calls of a Winterlock signer contract/)
  // a batch anywhere but at Safe's own batch contract
  refuses(() => describe({ ...callOf('batch'), to: OTHER }), /only through Safe’s own batch contract/)
})

test('sends nothing it can’t read: other calls, cut or padded data, data written in an unusual way', () => {
  refuses(() => describe({ chain: CHAIN, to: USDC, data: '0xa9059cbb' + '00'.repeat(64) }), /doesn’t send this kind of transaction/)
  const pay = callOf('payOwn')
  refuses(() => describe({ ...pay, data: pay.data.slice(0, -64) }), /cut off|unusual way/)
  refuses(() => describe({ ...pay, data: pay.data + '00'.repeat(32) }), /unusual way/)
  refuses(() => describe({ ...pay, data: pay.data.slice(0, 10 + 64 * 3) }), /cut off/)
  // the offset of the inner data moved: what a reader shows and what the Safe runs could differ
  const body = pay.data.slice(10)
  const moved = pay.data.slice(0, 10) + body.slice(0, 128) + (352n).toString(16).padStart(64, '0') + body.slice(192)
  refuses(() => describe({ ...pay, data: moved }), /cut off|unusual way/)
  // an address with bits above its 20 bytes
  refuses(() => describe({ ...pay, data: pay.data.slice(0, 10) + 'ff' + body.slice(2) }), /unusual way/)
  // no signature at all: nobody signed it
  const unsigned = pay.data.slice(0, 10) + body.slice(0, 64 * 10) + '0'.repeat(64) + '0'.repeat(64)
  refuses(() => describe({ ...pay, data: unsigned }), /no signature/)
  const editAdd = callOf('editAdd')
  refuses(() => describe({ ...editAdd, data: editAdd.data.slice(0, 10 + 64 * 9) }), /cut off/)
})

test('a target is one of Safe’s own Safes, a signer contract of the pinned code, or Safe’s batch contract: by its code', () => {
  const safe = { address: SAFE, is: 'safe' }
  const slot = (address) => '0x' + address.slice(2).padStart(64, '0')
  assert.equal(checkTarget(safe, SAFE_PROXY_CODE, SINGLETON_SLOT), `${SAFE} is a Safe, version 1.4.1.`)
  assert.equal(checkTarget(safe, SAFE_PROXY_CODE.toUpperCase().replace('0X', '0x'), SINGLETON_SLOT.toUpperCase().replace('0X', '0x')), `${SAFE} is a Safe, version 1.4.1.`)
  // every release the page knows: three proxies, eight addresses of Safe's code; the version is
  // that of the code the Safe runs, also where it kept its proxy and moved to a later release
  assert.deepEqual(Object.keys(PROXY).sort(), ['1.3.0', '1.4.1', '1.5.0'])
  assert.deepEqual(Object.values(SAFE_SINGLETONS).sort(), ['1.3.0', '1.3.0', '1.3.0', '1.3.0', '1.4.1', '1.4.1', '1.5.0', '1.5.0'])
  for (const [address, version] of Object.entries(SAFE_SINGLETONS))
    for (const code of Object.values(PROXY)) assert.equal(checkTarget(safe, code, slot(address)), `${SAFE} is a Safe, version ${version}.`)
  const unknown = /is not a Safe this page knows\. It sends only to a Safe made by one of Safe’s own factories, of version 1\.3\.0, 1\.4\.1 or 1\.5\.0\.$/
  refuses(() => checkTarget(safe, '0x', SINGLETON_SLOT), /no contract at/)
  refuses(() => checkTarget(safe, undefined, SINGLETON_SLOT), /no contract at/)
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE + '00', SINGLETON_SLOT), unknown)
  refuses(() => checkTarget(safe, '0x6080', SINGLETON_SLOT), unknown)
  // Safe's proxy in front of other code: an earlier release (1.1.1), another contract, nothing
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE, slot('0x34cfac646f301356faa8b21e94227e3583fe3f5f')), unknown)
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE, slot(OTHER)), unknown)
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE, '0x' + '0'.repeat(64)), unknown)
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE, '0xff' + SINGLETON_SLOT.slice(4)), unknown)
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE, undefined), unknown)
  // names every object has are no code and no address
  refuses(() => checkTarget(safe, 'constructor', SINGLETON_SLOT), unknown)

  const signer = { address: MEMBER, is: 'signer' }
  assert.equal(checkTarget(signer, SIGNER_CODE), `${MEMBER} is a Winterlock signer contract.`)
  refuses(() => checkTarget(signer, '0x'), /not a Winterlock signer contract/)
  refuses(() => checkTarget(signer, SIGNER_PREFIX), /not a Winterlock signer contract/)
  refuses(() => checkTarget(signer, SIGNER_PREFIX + '00'.repeat(32)), /not a Winterlock signer contract/)
  refuses(() => checkTarget(signer, SIGNER_CODE + '00'), /not a Winterlock signer contract/)
  // a proxy of the same shape to another contract
  refuses(() => checkTarget(signer, SIGNER_CODE.replace('47d22e63', '47d22e64')), /not a Winterlock signer contract/)
  refuses(() => checkTarget(signer, SAFE_PROXY_CODE), /not a Winterlock signer contract/)

  assert.equal(checkTarget({ address: BATCHER, is: 'batcher' }, '0x6080'), 'The batch goes through Safe’s own batch contract.')
  refuses(() => checkTarget({ address: BATCHER, is: 'batcher' }, '0x'), /batch contract is not on this network/)
  refuses(() => checkTarget({ address: OTHER, is: 'batcher' }, '0x6080'), /batch contract is not on this network/)
})

test('the sender is an ordinary account: no code, or only a pointer to code', () => {
  checkSender('0x')
  checkSender(undefined)
  checkSender('0xef0100' + 'ab'.repeat(20))
  refuses(() => checkSender('0x6080604052'), /contract account/)
  refuses(() => checkSender('0xef0100' + 'ab'.repeat(21)), /contract account/)
})

test('the time left of a signature, a wallet’s refusals and amounts, in plain words', () => {
  const now = (DEADLINE - 1800) * 1000
  assert.match(untilWords(DEADLINE, now).text, /^Valid until \d\d:\d\d.*: 30 minutes left\.$/)
  assert.equal(untilWords(DEADLINE, now).over, false)
  assert.match(untilWords(DEADLINE, (DEADLINE - 90) * 1000).text, /: 1 minute left\.$/)
  assert.match(untilWords(DEADLINE, (DEADLINE - 42) * 1000).text, /: 42 seconds left\.$/)
  assert.deepEqual([untilWords(DEADLINE, DEADLINE * 1000).over, untilWords(DEADLINE, (DEADLINE + 5) * 1000).over], [true, true])
  assert.match(untilWords(DEADLINE, DEADLINE * 1000).text, /That time is over: sign it again in your wallet\.$/)
  assert.equal(walletError({ code: 4001, message: 'User rejected the request.' }), 'You declined in your wallet. Nothing was sent.')
  assert.match(walletError({ code: 4902 }), /doesn’t know this network yet/)
  assert.match(walletError({ code: -32002 }), /waiting for you/)
  assert.equal(walletError({ message: 'insufficient funds for gas\nat x (y.js:1)' }), 'Your wallet answered: insufficient funds for gas')
  assert.equal(walletError(null), 'Your wallet gave no answer.')
  assert.deepEqual([eth(0n), eth(1n), eth(10n ** 18n), eth(12n * 10n ** 18n + 5n * 10n ** 17n)], ['0', '0.000000000000000001', '1', '12.5'])
  assert.deepEqual([networkName(1), networkName(84532), networkName(5)], ['Ethereum', 'Base Sepolia', 'the network with chain id 5'])
})

// ---- the page, with a stand-in document made from its own markup ----

class El {
  constructor(tag, attrs = '') {
    this.tag = tag
    this.name = /\bdata-send="([^"]*)"/.exec(attrs)?.[1]
    this.shows = (/\bdata-send-show="([^"]*)"/.exec(attrs)?.[1] ?? '').split(' ').filter(Boolean)
    this.hidden = /\shidden\b/.test(attrs)
    this.disabled = /\sdisabled\b/.test(attrs)
    Object.assign(this, { textContent: '', value: '', className: '', type: '', children: [], listeners: {}, classes: new Set() })
    this.classList = { toggle: (c, on) => (on ? this.classes.add(c) : this.classes.delete(c)) }
  }
  addEventListener(type, f) {
    ;(this.listeners[type] ??= []).push(f)
  }
  replaceChildren(...kids) {
    this.children = kids
  }
  fire(type) {
    for (const f of this.listeners[type] ?? []) f({ preventDefault() {} })
  }
}

/** A wallet that announces itself, answering from `answers` (a value, or a function of the
 * params); what it was asked, in order, is in `asked`. */
function wallet(answers = {}, info = {}) {
  const asked = []
  const all = {
    eth_requestAccounts: [ACCOUNT],
    eth_chainId: '0x' + CHAIN.toString(16),
    eth_getCode: ([address]) => (address === SAFE ? SAFE_PROXY_CODE : address === MEMBER ? SIGNER_CODE : address === BATCHER ? '0x6080' : '0x'),
    eth_getStorageAt: SINGLETON_SLOT,
    eth_estimateGas: '0x186a0',
    eth_sendTransaction: HASH,
    eth_getTransactionReceipt: null,
    ...answers,
  }
  return {
    asked,
    sent: () => asked.filter((a) => a.method === 'eth_sendTransaction'),
    detail: {
      info: { uuid: info.uuid ?? 'u-1', name: info.name ?? 'Other Wallet', rdns: info.rdns ?? 'example.other' },
      provider: {
        async request({ method, params }) {
          asked.push({ method, params })
          if (!(method in all)) throw Object.assign(new Error(`no such method ${method}`), { code: -32601 })
          const a = typeof all[method] === 'function' ? all[method](params) : all[method]
          if (a instanceof Error) throw a
          return a
        },
      },
    },
  }
}

/** The page opened at `hash` at the moment `now` (seconds), with `wallets` installed. */
async function open({ hash = '', wallets = [], ethereum, now = DEADLINE - 1800 } = {}) {
  const els = [...html.matchAll(/<(\w+)\b([^>]*\bdata-send(?:-show)?="[^>]*)>/g)].map((m) => new El(m[1], m[2]))
  const missing = []
  const timers = []
  const listeners = {}
  const clock = { now }
  const window = {
    ethereum,
    addEventListener: (type, f) => (listeners[type] ??= []).push(f),
    dispatchEvent(e) {
      if (e.type === 'eip6963:requestProvider') for (const w of wallets) for (const f of listeners['eip6963:announceProvider'] ?? []) f({ detail: w.detail })
      return true
    },
  }
  const location = { hash, pathname: '/send/', search: '' }
  const replaced = []
  const document = {
    querySelector(q) {
      const name = /^\[data-send="([^"]+)"\]$/.exec(q)?.[1]
      const el = els.find((e) => e.name === name)
      if (!el) missing.push(q)
      return el ?? null
    },
    querySelectorAll(q) {
      const name = /^\[data-send-show~="([^"]+)"\]$/.exec(q)?.[1]
      const found = els.filter((e) => e.shows.includes(name))
      if (!found.length) missing.push(q)
      return found
    },
    createElement: (tag) => new El(tag),
  }
  class At extends Date {
    static now() {
      return clock.now * 1000
    }
  }
  runInNewContext(script, {
    document, window, location, history: { replaceState: (...a) => replaced.push(a) }, Date: At, Event: class { constructor(type) { this.type = type } },
    setTimeout: (f) => timers.push(f), setInterval: (f) => timers.push(f), clearInterval() {},
  }, { filename: 'send.js' })
  const settle = async () => {
    for (let i = 0; i < 20; i++) await new Promise((r) => setImmediate(r))
  }
  await settle()
  const $ = (name) => els.find((e) => e.name === name)
  return {
    $, missing, clock, location, replaced, settle,
    /** whether every element shown for `name` is visible: itself and what it sits in */
    shown: (name) => els.filter((e) => e.shows.includes(name)).every((e) => !e.hidden),
    text: (name) => $(name).textContent,
    items: (name) => $(name).children.map((c) => c.textContent),
    async click(el) {
      ;(typeof el === 'string' ? $(el) : el).fire('click')
      await settle()
    },
    async choose(i = 0) {
      $('wallet-list').children[i].fire('click')
      await settle()
    },
    async paste(text) {
      $('paste').value = text
      $('paste-form').fire('submit')
      await settle()
    },
    /** lets what waits on a timer go on (the receipt's next try, the clock's next second) */
    async later() {
      for (const f of timers.splice(0)) f()
      await settle()
    },
    hashChange: async (to) => {
      location.hash = to
      for (const f of listeners.hashchange ?? []) f()
      await settle()
    },
  }
}

test('opened without a transaction: the form alone, no problem, nothing asked of a wallet', async () => {
  const w = wallet()
  const p = await open({ wallets: [w] })
  assert.deepEqual([p.shown('empty'), p.shown('read'), p.shown('problem')], [true, false, false])
  assert.deepEqual(w.asked, [])
  assert.deepEqual(p.missing, [])
})

test('opened with a link: what the transaction does before anything else, and the wallets found, Winterlock’s own left out', async () => {
  const w = wallet()
  const ours = wallet({}, { uuid: 'u-2', name: 'Winterlock', rdns: 'eth.winterlock' })
  const p = await open({ hash: link('payRelayed'), wallets: [ours, w, w] })
  assert.deepEqual([p.shown('empty'), p.shown('read'), p.shown('problem'), p.shown('sent')], [false, true, false, false])
  assert.equal(p.text('network'), 'Base Sepolia')
  assert.equal(p.text('target-kind'), 'The Safe')
  assert.equal(p.text('target'), SAFE)
  assert.deepEqual(p.items('does'), [`The Safe pays 0.0001 ETH to ${TO}.`])
  assert.equal(p.shown('fee'), true)
  assert.match(p.text('fee'), /^The Safe pays a fee of up to 0\.0000000000001 ETH to 0xfee0/)
  assert.equal(p.shown('deadline'), false)
  assert.equal(p.text('size'), `${(cases.payRelayed.data.length - 2) / 2} bytes`)
  assert.deepEqual([p.shown('wallets'), p.shown('no-wallet'), p.shown('connected'), p.shown('over')], [true, false, false, false])
  assert.deepEqual(p.$('wallet-list').children.map((b) => b.textContent), ['Other Wallet'])
  // nothing is asked of a wallet before the person chooses it, and the button can't send
  assert.deepEqual([w.asked, ours.asked], [[], []])
  assert.equal(p.$('send').disabled, true)
  assert.deepEqual(p.missing, [])
})

test('the chosen wallet: its account, the checks through it, then the exact call and nothing else', async () => {
  const w = wallet()
  const p = await open({ hash: link('payRelayed'), wallets: [w] })
  await p.choose()
  assert.deepEqual(w.asked.map((a) => a.method), ['eth_requestAccounts', 'eth_getCode', 'eth_chainId', 'eth_getCode', 'eth_getStorageAt', 'eth_estimateGas'])
  assert.deepEqual(plain(w.asked[1].params), [ACCOUNT, 'latest'])
  assert.deepEqual(plain(w.asked[3].params), [SAFE, 'latest'])
  assert.deepEqual(plain(w.asked[4].params), [SAFE, '0x0', 'latest'])
  assert.deepEqual(plain(w.asked[5].params), [{ from: ACCOUNT, to: SAFE, data: cases.payRelayed.data, value: '0x0' }])
  assert.deepEqual([p.shown('wallets'), p.shown('connected')], [false, true])
  assert.deepEqual([p.text('wallet-name'), p.text('account')], ['Other Wallet', ACCOUNT])
  assert.deepEqual(p.items('checks'), ['Your wallet is on Base Sepolia.', `${SAFE} is a Safe, version 1.4.1.`])
  assert.match(p.text('status'), /^Checked: the network expects it to succeed\. It takes about 100,000 units of gas/)
  assert.equal(p.$('send').disabled, false)
  assert.deepEqual(w.sent(), [])

  await p.click('send')
  // 100,000 and a quarter, and 30,000: room for the Safe's own bookkeeping
  assert.deepEqual(plain(w.sent().map((a) => a.params)), [[{ from: ACCOUNT, to: SAFE, data: cases.payRelayed.data, value: '0x0', gas: '0x' + (155000).toString(16) }]])
  assert.deepEqual([p.shown('sent'), p.shown('connected')], [true, false])
  assert.equal(p.text('hash'), HASH)
  assert.match(p.text('outcome'), /^Sent\. Waiting/)
  // a second press sends nothing more
  await p.click('send')
  assert.equal(w.sent().length, 1)
  assert.deepEqual(p.missing, [])
})

test('after sending: how it ended, by the receipt', async () => {
  for (const [status, words, warn] of [['0x1', /it succeeded\. Your Winterlock wallet shows the outcome/, false], ['0x0', /but it failed/, true]]) {
    let receipt = null
    const w = wallet({ eth_getTransactionReceipt: () => receipt })
    const p = await open({ hash: link('payOwn'), wallets: [w] })
    await p.choose()
    await p.click('send')
    await p.later()
    assert.match(p.text('outcome'), /^Sent\. Waiting/)
    receipt = { status }
    await p.later()
    assert.match(p.text('outcome'), words)
    assert.equal(p.$('outcome').classes.has('send-warn'), warn)
  }
})

test('a target that is not what it should be: said, and never sent, whatever is pressed', async () => {
  const bad = [
    [{ eth_getCode: ([a]) => (a === SAFE ? '0x6080604052' : '0x') }, /is not a Safe this page knows/],
    [{ eth_getCode: () => '0x' }, /There is no contract at/],
    [{ eth_getStorageAt: '0x00000000000000000000000034cfac646f301356faa8b21e94227e3583fe3f5f' }, /is not a Safe this page knows/],
    [{ eth_getCode: ([a]) => (a === ACCOUNT ? '0x6080604052' : SAFE_PROXY_CODE) }, /This account is a contract account/],
  ]
  for (const [answers, words] of bad) {
    const w = wallet(answers)
    const p = await open({ hash: link('payOwn'), wallets: [w] })
    await p.choose()
    assert.match(p.text('status'), words)
    assert.equal(p.$('status').classes.has('send-warn'), true)
    assert.equal(p.$('send').disabled, true)
    await p.click('send')
    assert.deepEqual(w.sent(), [])
    assert.equal(w.asked.some((a) => a.method === 'eth_estimateGas'), false)
  }
})

test('a shared Safe of another of Safe’s releases: checked and sent like the wallet’s own', async () => {
  const w = wallet({ eth_getCode: ([a]) => (a === SAFE ? PROXY['1.3.0'] : '0x'), eth_getStorageAt: '0x000000000000000000000000d9db270c1b5e3bd161e8c8503c55ceabee709552' })
  const p = await open({ hash: link('swapOwner'), wallets: [w] })
  await p.choose()
  assert.deepEqual(p.items('checks'), ['Your wallet is on Base Sepolia.', `${SAFE} is a Safe, version 1.3.0.`])
  await p.click('send')
  assert.equal(w.sent().length, 1)
})

test('a management call: its signer contract checked, a batch’s every target', async () => {
  const w = wallet()
  const p = await open({ hash: link('batch'), wallets: [w] })
  assert.equal(p.text('target-kind'), 'Safe’s batch contract')
  assert.equal(p.items('does').length, 2)
  await p.choose()
  assert.deepEqual(plain(w.asked.filter((a) => a.method === 'eth_getCode').map((a) => a.params[0])), [ACCOUNT, BATCHER, MEMBER])
  assert.equal(w.asked.some((a) => a.method === 'eth_getStorageAt'), false)
  assert.deepEqual(p.items('checks'), ['Your wallet is on Base Sepolia.', 'The batch goes through Safe’s own batch contract.', `${MEMBER} is a Winterlock signer contract.`])
  assert.equal(p.$('send').disabled, false)
  // a contract of another code where the signer contract should be
  const other = wallet({ eth_getCode: ([a]) => (a === MEMBER ? SAFE_PROXY_CODE : a === BATCHER ? '0x6080' : '0x') })
  const q = await open({ hash: link('editAdd'), wallets: [other] })
  await q.choose()
  assert.match(q.text('status'), /is not a Winterlock signer contract/)
  assert.equal(q.$('send').disabled, true)
})

test('a transaction the network expects to fail is not sent; the network’s answer is shown', async () => {
  const w = wallet({ eth_estimateGas: Object.assign(new Error('execution reverted: GS026'), { code: 3 }) })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  assert.match(p.text('status'), /didn’t confirm that this transaction would succeed, so this page doesn’t send it\..*The answer was: execution reverted: GS026$/)
  assert.equal(p.$('send').disabled, true)
  await p.click('send')
  assert.deepEqual(w.sent(), [])
})

test('a wallet on another network is asked to switch, and nothing goes on where it stays', async () => {
  let chain = '0x1'
  const w = wallet({ eth_chainId: () => chain, wallet_switchEthereumChain: () => ((chain = '0x14a34'), null) })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  assert.deepEqual(plain(w.asked.find((a) => a.method === 'wallet_switchEthereumChain').params), [{ chainId: '0x14a34' }])
  assert.equal(p.$('send').disabled, false)

  const stays = wallet({ eth_chainId: '0x1', wallet_switchEthereumChain: null })
  const q = await open({ hash: link('payOwn'), wallets: [stays] })
  await q.choose()
  assert.match(q.text('status'), /Your wallet is not on Base Sepolia/)
  assert.equal(stays.asked.some((a) => a.method === 'eth_getCode' && a.params[0] === SAFE), false)
  assert.equal(q.$('send').disabled, true)

  const unknown = wallet({ eth_chainId: '0x1', wallet_switchEthereumChain: Object.assign(new Error('Unrecognized chain ID'), { code: 4902 }) })
  const r = await open({ hash: link('payOwn'), wallets: [unknown] })
  await r.choose()
  assert.match(r.text('status'), /doesn’t know this network yet/)

  // checked on one network, moved to another before the press: not sent
  let now = '0x14a34'
  const moves = wallet({ eth_chainId: () => now })
  const s = await open({ hash: link('payOwn'), wallets: [moves] })
  await s.choose()
  now = '0x1'
  await s.click('send')
  assert.match(s.text('status'), /changed its network/)
  assert.deepEqual(moves.sent(), [])
})

test('declined in the wallet: said plainly; another wallet can be chosen', async () => {
  const no = Object.assign(new Error('User rejected the request.'), { code: 4001 })
  const w = wallet({ eth_requestAccounts: no })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  assert.equal(p.text('status'), 'You declined in your wallet. Nothing was sent.')
  assert.equal(p.$('send').disabled, true)
  await p.click('other-wallet')
  assert.deepEqual([p.shown('wallets'), p.shown('connected')], [true, false])
  assert.equal(p.text('status'), '')

  const atSend = wallet({ eth_sendTransaction: no })
  const q = await open({ hash: link('payOwn'), wallets: [atSend] })
  await q.choose()
  await q.click('send')
  assert.equal(q.text('status'), 'You declined in your wallet. Nothing was sent.')
  assert.deepEqual([q.shown('sent'), q.$('send').disabled], [false, false])
})

test('a management call shows the time left, and past its deadline nothing can be sent', async () => {
  const w = wallet()
  const p = await open({ hash: link('editAdd'), wallets: [w], now: DEADLINE - 600 })
  assert.equal(p.shown('deadline'), true)
  assert.match(p.text('deadline'), /: 10 minutes left\.$/)
  await p.choose()
  assert.equal(p.$('send').disabled, false)
  // the time runs out with the page open
  p.clock.now = DEADLINE + 1
  await p.later()
  assert.match(p.text('deadline'), /That time is over/)
  assert.deepEqual([p.shown('over'), p.$('send').disabled], [true, true])

  const late = await open({ hash: link('editAdd'), wallets: [wallet()], now: DEADLINE + 60 })
  assert.deepEqual([late.shown('over'), late.shown('wallets'), late.$('send').disabled], [true, false, true])
  assert.equal(late.$('deadline').classes.has('send-warn'), true)
})

test('no wallet in the browser: said, with the other way; one that only sets window.ethereum is found', async () => {
  const p = await open({ hash: link('payOwn') })
  await p.later()
  assert.deepEqual([p.shown('wallets'), p.shown('no-wallet')], [true, true])
  const w = wallet()
  const q = await open({ hash: link('payOwn'), ethereum: w.detail.provider })
  await q.later()
  assert.deepEqual(q.$('wallet-list').children.map((b) => b.textContent), ['The wallet in this browser'])
  assert.equal(q.shown('no-wallet'), false)
})

test('a link or a text the page can’t send: the reason, the form again, no wallet asked', async () => {
  const w = wallet()
  const p = await open({ hash: `${link('payOwn')}&value=1`, wallets: [w] })
  assert.deepEqual([p.shown('problem'), p.shown('empty'), p.shown('read')], [true, true, false])
  assert.match(p.text('problem'), /carries ETH from the sending account/)
  await p.paste(json('batchOfOther'))
  assert.match(p.text('problem'), /only management calls of a Winterlock signer contract/)
  assert.equal(p.shown('read'), false)
  // then one it reads: the problem goes
  await p.paste(json('cancel'))
  assert.deepEqual([p.shown('problem'), p.shown('empty'), p.shown('read')], [false, false, true])
  assert.deepEqual(p.items('does'), ['A cancellation: it uses up the Safe’s next transaction number and does nothing else.'])
  // "Read another transaction": the form again, and the link's transaction out of the address
  await p.click('another')
  assert.deepEqual([p.shown('empty'), p.shown('read')], [true, false])
  assert.deepEqual(plain(p.replaced), [[null, '', '/send/']])
  assert.deepEqual(w.asked, [])
})

test('the parts typed in: network, address and data', async () => {
  const p = await open({ wallets: [wallet()] })
  p.$('parts-network').value = String(CHAIN)
  p.$('parts-to').value = ` ${cases.swapOwner.to} `
  p.$('parts-data').value = `${cases.swapOwner.data}\n`
  p.$('parts-form').fire('submit')
  await p.settle()
  assert.equal(p.shown('read'), true)
  assert.deepEqual(p.items('does'), [`It changes who controls the Safe: the owner ${MEMBER} leaves, and ${NEW_OWNER} becomes an owner.`])
  assert.equal(p.$('does').children[0].className, 'send-warn')
})

test('another link in the same tab replaces the transaction, and the wallet’s checks start anew', async () => {
  const w = wallet()
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  assert.equal(p.$('send').disabled, false)
  await p.hashChange(link('cancel'))
  assert.deepEqual(p.items('does'), ['A cancellation: it uses up the Safe’s next transaction number and does nothing else.'])
  assert.deepEqual([p.shown('wallets'), p.shown('connected'), p.$('send').disabled], [true, false, true])
  await p.click('send')
  assert.deepEqual(w.sent(), [])
})

test('the page asks no server for anything and keeps nothing', () => {
  for (const word of ['fetch(', 'XMLHttpRequest', 'WebSocket', 'EventSource', 'sendBeacon', 'localStorage', 'sessionStorage', 'indexedDB', 'document.cookie', 'import(', 'importScripts', 'eval(', 'innerHTML', 'window.open'])
    assert.equal(script.includes(word), false, word)
  // what the page loads: its own files, by relative paths, so it works in any folder and under a gateway's path
  const loaded = [...html.matchAll(/<(?:script|link|img|iframe|source|use)\b[^>]*?\b(?:src|href)="([^"]+)"/g)].map((m) => m[1])
  assert.ok(loaded.includes('send.js'))
  for (const url of loaded) assert.match(url, /^(?:\.\.\/design\/|send\.js$|data:image\/svg\+xml,)/, url)
  assert.equal(/<form\b[^>]*\baction=/.test(html), false)
  assert.equal(/<base\b/.test(html), false)
  assert.match(html, /<meta name="referrer" content="no-referrer">/)
  // no page of the site is addressed from its root
  for (const m of html.matchAll(/\b(?:src|href)="(\/[^"]*)"/g)) assert.fail(`a path from the root: ${m[1]}`)
})
