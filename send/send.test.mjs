import { readFileSync, readdirSync } from 'node:fs'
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
const { parseInput, describe, checkTarget, checkSender, checkRan, checkHolds, outcomeOf, untilWords, walletError, networkName, eth, Refused, NETWORKS, SAFE_PROXIES, SAFE_SINGLETONS, SAFE_EVENTS, SIGNER_PREFIX, BATCHER } = fixture.exports
/** Safe's proxies by release, and the proxy a Winterlock wallet's own Safe has. */
const PROXY = Object.fromEntries(Object.entries(SAFE_PROXIES).map(([code, version]) => [version, code]))
const SAFE_PROXY_CODE = PROXY['1.4.1']
/** The proxy of Safe's release 1.3.0, and that release's code: a Safe the page doesn't send to. */
const PROXY_130 = '0x608060405273ffffffffffffffffffffffffffffffffffffffff600054167fa619486e0000000000000000000000000000000000000000000000000000000060003514156050578060005260206000f35b3660008037600080366000845af43d6000803e60008114156070573d6000fd5b3d6000f3fea2646970667358221220d1429297349653a4918076d650332de1a1068c5f3e07c5c82360c277770b955264736f6c63430007060033'
const SINGLETON_130 = '0xd9db270c1b5e3bd161e8c8503c55ceabee709552'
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
const slotOf = (address) => '0x' + address.slice(2).padStart(64, '0')
const SINGLETON_SLOT = slotOf('0x29fcb43b46531bca003ddc8fcb67ffe91900c762')
const SIGNER_CODE = SIGNER_PREFIX + '77'.repeat(32)
const DEADLINE = 1_800_000_000
const ACCOUNT = '0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'
const ACCOUNT2 = '0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb'
const HASH = '0x' + 'cd'.repeat(32)
/** What a Safe's execTransaction returns: true, false. */
const TRUE = '0x' + '0'.repeat(63) + '1'
const FALSE = '0x' + '0'.repeat(64)
/** The keys of the test data, in the short form the page shows. */
const KEY = '0x77777777…77777777'
const MANAGER_KEY = '0x88888888…88888888'
const RECOVER_KEY = '0x99999999…99999999'
const ONE_TIME_KEY = '0x66666666…66666666'
const DEVICE_RIGHTS = 'This key approves the Safe’s transactions and signs messages for the Safe.'

const callOf = (name) => ({ chain: CHAIN, to: cases[name].to.toLowerCase(), data: cases[name].data })
const read = (name) => plain(describe(callOf(name)))
const link = (name, chain = CHAIN) => `#c=${chain}&to=${cases[name].to}&data=${cases[name].data}`
const json = (name, more = {}) => JSON.stringify({ chainId: CHAIN, to: cases[name].to, value: '0', data: cases[name].data, ...more })

// A call's data, taken apart and put together by hand: what no encoder of the wallet writes.
const w = (n) => BigInt(n).toString(16).padStart(64, '0')
const pad = (hex) => hex + '0'.repeat((64 - (hex.length % 64)) % 64)
/** the 32-byte words after the four bytes that name the function */
const wordsOf = (data) => data.slice(10).match(/.{64}/g)
/** `data` with its words changed: { index: word } */
const withWords = (data, changes) => data.slice(0, 10) + wordsOf(data).map((word, i) => changes[i] ?? word).join('')
/** one call of a batch as Safe's batch contract reads it, and a batch of such calls */
const part = (to, data, operation = 0, value = 0n) => operation.toString(16).padStart(2, '0') + to.slice(2) + w(value) + w((data.length - 2) / 2) + data.slice(2)
const batchCall = (...parts) => ({ chain: CHAIN, to: BATCHER, data: '0x8d80ff0a' + w(32) + w(parts.join('').length / 2) + pad(parts.join('')) })
/** an `edit` with the rights of its key changed */
const editWithRights = (rights, name = 'editAdd') => plain(describe({ ...callOf(name), data: withWords(cases[name].data, { 7: w(rights) }) })).lines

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

test('the exit tool’s output: the page reads its samples as the tool writes them, and says what each does', () => {
  // exit/check.sh writes these on a local chain, from wallets it made there
  const samples = new URL('../exit/check/samples/', import.meta.url)
  const names = readdirSync(samples).filter((name) => name.endsWith('.json')).sort()
  assert.deepEqual(names, ['register.json', 'swap-owner.json'])
  const seen = {}
  for (const name of names) {
    const text = readFileSync(new URL(name, samples), 'utf8')
    // one line of JSON: the network's number, the target, no ETH from the sender, the data
    assert.match(text, /^\{[^\n]*\}\n?$/, name)
    const sample = JSON.parse(text)
    assert.deepEqual(Object.keys(sample), ['chainId', 'to', 'value', 'data'], name)
    assert.equal(sample.value, '0', name)
    // a sample for a chain the page doesn't send on is refused for its network, and for nothing else:
    // the same text with one of the page's networks is read as it is written
    let onPage = text
    if (!NETWORKS.some(([id]) => id === sample.chainId)) {
      refuses(() => parseInput(text), new RegExp(`^This transaction is for the network with chain id ${sample.chainId}\\. For now this page sends only on `))
      onPage = text.replace(`"chainId": ${sample.chainId},`, `"chainId": ${CHAIN},`)
      assert.notEqual(onPage, text, name)
    }
    const call = parseInput(onPage)
    assert.deepEqual(plain(call), { chain: NETWORKS.some(([id]) => id === sample.chainId) ? sample.chainId : CHAIN, to: sample.to.toLowerCase(), data: sample.data }, name)
    seen[name] = plain(describe(call))
  }
  // a new key in the wallet's signer contract: which key, for which Safe, and until when its signature counts
  const register = seen['register.json']
  assert.equal(register.kind, 'signer')
  assert.deepEqual(register.targets, [{ address: register.target, is: 'signer' }])
  assert.match(register.lines[0].text, /^It puts the key 0x[0-9a-f]{8}…[0-9a-f]{8} in row \d+ of group \d+ of this signer contract, for the Safe 0x[0-9a-f]{40}\.$/)
  assert.ok(register.lines.every((line) => !line.warn))
  assert.ok(Number.isInteger(register.deadline) && register.deadline > 0)
  assert.equal(register.fee, null)
  // another owner for the Safe: said as a change of who controls it, and no fee signed
  const swap = seen['swap-owner.json']
  assert.equal(swap.kind, 'safe')
  assert.equal(swap.lines.length, 1)
  assert.equal(swap.lines[0].warn, true)
  assert.match(swap.lines[0].text, /^It changes who controls the Safe: the owner 0x[0-9a-f]{40} leaves, and 0x[0-9a-f]{40} becomes an owner\.$/)
  assert.equal(swap.fee, null)
  assert.equal(swap.deadline, null)
})

test('refuses what is no call, what carries ETH from the sender, and what can’t be told apart', () => {
  refuses(() => parseInput(''), /Nothing to read yet/)
  refuses(() => parseInput('hello'), /no transaction/)
  refuses(() => parseInput(cases.payOwn.data), /no transaction/)
  refuses(() => parseInput('{"chainId": 84532, "to": "0x'), /a part of it is missing or changed/)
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
  refuses(() => parseInput(json('payOwn', { data: '0x' + '00'.repeat(131073) })), /larger than a network accepts/)
  // megabytes of it, from the text and from a link: refused by its length, before anything reads through it
  refuses(() => parseInput(json('payOwn', { data: '0x' + 'ab'.repeat(9 * 1024 * 1024) })), /larger than a network accepts/)
  refuses(() => parseInput(`#c=84532&to=${SAFE}&data=0x${'ab'.repeat(9 * 1024 * 1024)}`), /larger than a network accepts/)
  // a link that names a part twice: which one would be sent?
  refuses(() => parseInput(`${link('payOwn')}&to=${OTHER}`), /names a part twice/)
})

test('the networks: the wallet’s three test networks, and a call for any other is refused when it is read', () => {
  assert.deepEqual(plain(NETWORKS), [[84532, 'Base Sepolia'], [421614, 'Arbitrum Sepolia'], [11155111, 'Sepolia']])
  for (const [id] of NETWORKS) {
    assert.equal(parseInput(json('payOwn', { chainId: id })).chain, id)
    assert.equal(parseInput(link('payOwn', id)).chain, id)
  }
  const only = / For now this page sends only on the test networks Base Sepolia, Arbitrum Sepolia and Sepolia\.$/
  for (const id of [1, 8453, 42161, 10, 5, 31337, 84531, 84533]) {
    refuses(() => parseInput(json('payOwn', { chainId: id })), only)
    refuses(() => parseInput(json('payOwn', { chainId: '0x' + id.toString(16) })), only)
    refuses(() => parseInput(link('payOwn', id)), only)
  }
  refuses(() => parseInput(link('payOwn', 1)), /^This transaction is for the network with chain id 1\. /)
  // the form offers those three, the wallet's first choice first, and no other
  const select = /<select\b[^>]*data-send="parts-network"[^>]*>([\s\S]*?)<\/select>/.exec(html)[1]
  const options = [...select.matchAll(/<option value="(\d+)">([^<]*)<\/option>/g)].map((m) => [Number(m[1]), m[2]])
  assert.deepEqual(options, plain(NETWORKS).map(([id, name]) => [id, `${name} (test network)`]))
  assert.equal((select.match(/<option\b/g) ?? []).length, 3)
})

test('a payment: what the Safe pays', () => {
  assert.deepEqual(read('payOwn'), {
    kind: 'safe', target: SAFE, targets: [{ address: SAFE, is: 'safe' }],
    lines: [{ text: `The Safe pays 0.0001 ETH to ${TO}.` }], fee: null, holds: null, deadline: null,
  })
  assert.deepEqual(read('payRelayed').lines, [{ text: `The Safe pays 0.0001 ETH to ${TO}.` }])
  assert.deepEqual(read('cancel').lines, [{ text: 'A cancellation: it uses the Safe’s next transaction number and does nothing else.' }])
  assert.deepEqual(read('token').lines, [{ text: `The Safe sends tokens of the contract ${USDC} to ${TO}: 1000000 of the token’s smallest unit.` }])
  assert.deepEqual(read('call').lines, [{ text: `The Safe calls the contract ${OTHER} with 5 bytes of data (0xdeadbeef), and sends 0.000000000000000005 ETH with the call.` }])
})

test('the fee a Safe transaction was signed with: always said where a price is signed; who gets it, in what, and about how much', () => {
  const fee = (name, changes = {}) => plain(describe({ ...callOf(name), data: withWords(cases[name].data, changes) })).fee
  // the words of execTransaction: 4 safeTxGas, 5 baseGas, 6 gasPrice, 7 gasToken, 8 refundReceiver
  const notALimit = 'This is not a limit: the amount depends on the gas the transaction uses.'
  // no price: the Safe pays nothing, whatever the gas amounts say
  assert.equal(fee('payOwn'), null)
  assert.equal(fee('payRelayed', { 6: w(0) }), null)
  // in ETH, with gas amounts: (60,000 + 40,000) × 1 wei, as "about"
  assert.deepEqual(fee('payRelayed'), { text: `The Safe pays a fee in ETH to ${RECEIVER}: about 0.0000000000001 ETH. ${notALimit}` })
  // one of the two gas amounts is enough for a figure
  assert.match(fee('payRelayed', { 4: w(0) }).text, /: about 0\.00000000000004 ETH\. This is not a limit/)
  assert.match(fee('payRelayed', { 5: w(0) }).text, /: about 0\.00000000000006 ETH\. This is not a limit/)
  // in ETH, a price and no gas amounts: no figure, and the receiver is whoever sends it
  assert.deepEqual(fee('payFeeOpen'), { text: 'The Safe pays a fee in ETH to the account that sends it. No amount is fixed: the Safe pays for the gas the transaction uses, at up to 0.000000002 ETH for each unit of gas.' })
  assert.match(fee('payFeeOpen', { 8: w(BigInt(RECEIVER)) }).text, new RegExp(`^The Safe pays a fee in ETH to ${RECEIVER}\\. No amount is fixed`))
  // in a token, with gas amounts and without
  assert.deepEqual(fee('payFeeToken'), { text: `The Safe pays a fee in the token ${USDC} to ${RECEIVER}: about 300000 of the token’s smallest unit. ${notALimit}` })
  assert.deepEqual(fee('payFeeTokenOpen'), { text: `The Safe pays a fee in the token ${USDC} to ${RECEIVER}. No amount is fixed: the Safe pays for the gas the transaction uses, at 3 of the token’s smallest unit for each unit of gas.` })
  assert.match(fee('payFeeToken', { 8: w(0) }).text, new RegExp(`^The Safe pays a fee in the token ${USDC} to the account that sends it: about 300000 `))
  // a large price in a token with no gas amounts, to an address of its own: it was not shown at all
  const drain = fee('payOwn', { 6: w(10n ** 30n), 7: w(BigInt(USDC)), 8: w(BigInt(OTHER)) })
  assert.equal(drain.text, `The Safe pays a fee in the token ${USDC} to ${OTHER}. No amount is fixed: the Safe pays for the gas the transaction uses, at 1000000000000000000000000000000 of the token’s smallest unit for each unit of gas.`)
  // no fee line calls its figure a ceiling
  for (const name of ['payRelayed', 'payFeeOpen', 'payFeeToken', 'payFeeTokenOpen']) assert.equal(/\bup to \d[\d.]* (ETH|of)\b(?! for each unit)/.test(fee(name).text), false, name)
})

test('a Safe’s batch: each call in words; another contract’s code run as the Safe: said first, as a warning', () => {
  assert.deepEqual(read('safeBatch').lines, [
    { text: `Call 1 of 2: The Safe pays 0.0001 ETH to ${TO}.` },
    { text: `Call 2 of 2: The Safe sends tokens of the contract ${USDC} to ${TO}: 1000000 of the token’s smallest unit.` },
  ])
  // a call of the Safe to itself with no data is a cancellation only alone: in a batch it is one
  // call among the others, and the batch does what the others do
  assert.deepEqual(read('safeBatchWithSelf').lines, [
    { text: 'Call 1 of 2: The Safe calls itself with no data, which changes nothing.' },
    { text: `Call 2 of 2: The Safe pays 0.0001 ETH to ${TO}.` },
  ])
  assert.deepEqual(read('selfWithEth').lines, [{ text: 'The Safe sends 0.0001 ETH to itself, which changes nothing.' }])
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
    lines: [{ text: `It puts the key ${KEY} in row 0 of group 1 of this signer contract, for the Safe ${SAFE}.` }, { text: DEVICE_RIGHTS }],
    fee: null, deadline: DEADLINE,
  })
  assert.deepEqual(read('editRemove').lines, [{ text: 'It removes the key in row 2 of group 1 of this signer contract.' }])
  assert.deepEqual(read('retireGroup').lines, [{ text: 'It ends every key in group 2 of this signer contract.' }])
  assert.equal(read('retireGroup').deadline, DEADLINE)
})

test('the key an edit puts in: which key, for which Safe, and what it may do; a key that controls the wallet as a warning', () => {
  // a manager key: for no one Safe, and whoever holds it controls the wallet
  assert.deepEqual(read('editManager').lines, [
    { text: `It puts the key ${MANAGER_KEY} in row 1 of group 0 of this signer contract.` },
    { warn: true, text: 'This key adds and removes every other key. Whoever holds it controls the wallet.' },
  ])
  // a key that can reset the signer contract
  assert.deepEqual(read('editRecover').lines, [
    { text: `It puts the key ${RECOVER_KEY} in row 2 of group 0 of this signer contract.` },
    { warn: true, text: 'This key can reset the signer contract to a new manager.' },
  ])
  // a set of one-time keys, for a Safe's transactions
  assert.deepEqual(read('editOneTime').lines, [
    { text: `It puts a set of one-time keys (${ONE_TIME_KEY}) in row 1 of group 1 of this signer contract, for the Safe ${SAFE}.` },
    { text: 'Each of these keys approves the Safe’s transactions.' },
  ])
  // every right in words, by the contract's numbers: 1, 2, 4, 8, 16, 32
  const rights = (n) => editWithRights(n).slice(1)
  assert.deepEqual(rights(2), [{ text: 'This key may replace itself.' }])
  assert.deepEqual(rights(4), [{ text: 'This key may register one-time keys for payments.' }])
  assert.deepEqual(rights(8), [{ text: 'This key approves the Safe’s transactions.' }])
  assert.deepEqual(rights(16), [{ text: 'This key signs messages for the Safe.' }])
  assert.deepEqual(rights(12), [{ text: 'This key may register one-time keys for payments and approves the Safe’s transactions.' }])
  // the manager's own rights, and all ordinary rights together: the warning stays
  assert.deepEqual(rights(3), [{ warn: true, text: 'This key adds and removes every other key and may replace itself. Whoever holds it controls the wallet.' }])
  assert.deepEqual(rights(31), [{ warn: true, text: 'This key adds and removes every other key, may replace itself, may register one-time keys for payments, approves the Safe’s transactions and signs messages for the Safe. Whoever holds it controls the wallet.' }])
  assert.deepEqual(rights(40), [{ warn: true, text: 'This key approves the Safe’s transactions and can reset the signer contract to a new manager.' }])
  // a payment key's line is no warning, and a manager key hidden among other rights is one
  for (let n = 1; n < 64; n++) assert.equal(rights(n).some((l) => l.warn), (n & 1) !== 0 || (n & 32) !== 0, String(n))
  // no rights, or rights the page doesn't know: the number, as a warning
  assert.deepEqual(rights(0), [{ warn: true, text: 'The rights of this key are written as the number 0. This page doesn’t know what it allows.' }])
  assert.deepEqual(rights(64), [{ warn: true, text: 'The rights of this key are written as the number 64. This page doesn’t know what it allows.' }])
  assert.deepEqual(rights(200), [
    { text: 'This key approves the Safe’s transactions.' },
    { warn: true, text: 'The rights of this key are written as the number 200. This page doesn’t know all that it allows.' },
  ])
  assert.deepEqual(rights(255).map((l) => l.warn), [true, true])
  // the first line names the key and its place whatever the rights are
  for (const n of [0, 1, 24, 32, 200]) assert.equal(editWithRights(n)[0].text, `It puts the key ${KEY} in row 0 of group 1 of this signer contract, for the Safe ${SAFE}.`)
})

test('a batch of management calls through Safe’s batch contract: every part, every target, the earliest deadline', () => {
  assert.deepEqual(read('batch'), {
    kind: 'batch', target: BATCHER, targets: [{ address: BATCHER, is: 'batcher' }, { address: MEMBER, is: 'signer' }],
    lines: [{ text: `It puts the key ${KEY} in row 0 of group 1 of this signer contract, for the Safe ${SAFE}.` }, { text: DEVICE_RIGHTS }, { text: 'It ends every key in group 2 of this signer contract.' }],
    fee: null, deadline: DEADLINE - 600,
  })
  const two = read('batchTwoMembers')
  assert.deepEqual(two.targets, [{ address: BATCHER, is: 'batcher' }, { address: MEMBER, is: 'signer' }, { address: OTHER_MEMBER, is: 'signer' }])
  assert.deepEqual(two.lines, [{ text: `It ends every key in group 2 of this signer contract (${MEMBER}).` }, { text: `It ends every key in group 3 of this signer contract (${OTHER_MEMBER}).` }])
  refuses(() => describe(callOf('batchWithValue')), /moves ETH or runs another contract’s code/)
  refuses(() => describe(callOf('batchOfOther')), /only management calls of a Winterlock signer contract/)
  // a batch anywhere but at Safe's own batch contract
  refuses(() => describe({ ...callOf('batch'), to: OTHER }), /only through Safe’s own batch contract/)
  // a batch put together here reads like the wallet's own
  assert.deepEqual(plain(describe(batchCall(part(MEMBER, cases.retireGroup.data), part(OTHER_MEMBER, withWords(cases.retireGroup.data, { 1: w(3) }))))), two)
  // a manager key in a batch keeps its warning, and a key's signer contract is named where the batch has several
  const manager = plain(describe(batchCall(part(MEMBER, cases.editManager.data), part(OTHER_MEMBER, cases.editAdd.data), part(MEMBER, cases.editRecover.data)))).lines
  assert.deepEqual(manager, [
    { text: `It puts the key ${MANAGER_KEY} in row 1 of group 0 of this signer contract (${MEMBER}).` },
    { warn: true, text: 'This key adds and removes every other key. Whoever holds it controls the wallet.' },
    { text: `It puts the key ${KEY} in row 0 of group 1 of this signer contract (${OTHER_MEMBER}), for the Safe ${SAFE}.` },
    { text: DEVICE_RIGHTS },
    { text: `It puts the key ${RECOVER_KEY} in row 2 of group 0 of this signer contract (${MEMBER}).` },
    { warn: true, text: 'This key can reset the signer contract to a new manager.' },
  ])
  refuses(() => describe(batchCall(part(MEMBER, cases.retireGroup.data, 1))), /moves ETH or runs another contract’s code/)
  refuses(() => describe(batchCall(part(MEMBER, cases.retireGroup.data, 0, 1n))), /moves ETH or runs another contract’s code/)
  refuses(() => describe(batchCall(part(SAFE, cases.payOwn.data))), /only management calls of a Winterlock signer contract/)
})

test('sends nothing it can’t read: other calls, cut or padded data, data written in an unusual way', () => {
  refuses(() => describe({ chain: CHAIN, to: USDC, data: '0xa9059cbb' + '00'.repeat(64) }), /doesn’t send this kind of transaction/)
  const pay = callOf('payOwn')
  refuses(() => describe({ ...pay, data: pay.data.slice(0, -64) }), /incomplete|unusual way/)
  refuses(() => describe({ ...pay, data: pay.data + '00'.repeat(32) }), /unusual way/)
  refuses(() => describe({ ...pay, data: pay.data.slice(0, 10 + 64 * 3) }), /incomplete/)
  // the offset of the inner data moved: what a reader shows and what the Safe runs could differ
  const body = pay.data.slice(10)
  const moved = pay.data.slice(0, 10) + body.slice(0, 128) + (352n).toString(16).padStart(64, '0') + body.slice(192)
  refuses(() => describe({ ...pay, data: moved }), /incomplete|unusual way/)
  // an address with bits above its 20 bytes
  refuses(() => describe({ ...pay, data: pay.data.slice(0, 10) + 'ff' + body.slice(2) }), /unusual way/)
  // no signature at all: nobody signed it
  const unsigned = pay.data.slice(0, 10) + body.slice(0, 64 * 10) + '0'.repeat(64) + '0'.repeat(64)
  refuses(() => describe({ ...pay, data: unsigned }), /no signature/)
  const editAdd = callOf('editAdd')
  refuses(() => describe({ ...editAdd, data: editAdd.data.slice(0, 10 + 64 * 9) }), /incomplete/)
})

test('a management call is held to the one usual way of writing it, alone and in a batch: nothing after it, nothing moved', () => {
  const unusual = /^The data is written in an unusual way\. This page doesn’t send it\.$/
  const odd = /unusual way|incomplete/
  const edit = cases.editAdd.data
  const retire = cases.retireGroup.data
  const words = wordsOf(edit)
  // where the signed part and the new key's own proof start, in words: 11 and 17
  const [grantAt, possessionAt] = [Number(BigInt('0x' + words[8])) / 32, Number(BigInt('0x' + words[9])) / 32]
  assert.deepEqual([grantAt, possessionAt, words.length], [11, 17, 20])
  // the signed part a second time after everything else, with a deadline in the year 2100, and the
  // call pointing there: a contract reads that one, and a reader of the usual place the other
  const far = 4102444800
  const movedGrant = edit.slice(0, 10) + words.slice(0, 8).join('') + w(words.length * 32) + words.slice(9).join('') + w(far) + words.slice(grantAt + 1, possessionAt).join('')
  // the new key's own proof a second time at the end, and the call pointing there
  const movedPossession = edit.slice(0, 10) + words.slice(0, 9).join('') + w(words.length * 32) + words.slice(10).join('') + words.slice(possessionAt).join('')
  const retireWords = wordsOf(retire)
  const movedRetire = retire.slice(0, 10) + retireWords.slice(0, 2).join('') + w(retireWords.length * 32) + retireWords.slice(3).join('') + w(far) + retireWords.slice(5).join('')
  const bad = [
    // bytes after the call: one, a word of zeros, a lot
    [edit + 'ff', unusual], [edit + '00'.repeat(32), unusual], [edit + 'ee'.repeat(100_000), unusual],
    [retire + 'ff', unusual], [retire + '00'.repeat(32), unusual], [retire + 'aa'.repeat(64), unusual],
    // a part moved
    [movedGrant, odd], [movedPossession, odd], [movedRetire, odd],
    // the proof inside the signed part not where it belongs
    [withWords(edit, { 12: w(96) }), odd], [withWords(retire, { 5: w(96) }), odd],
    // numbers larger than their place: rows above 128 bits, a Safe's address above 20 bytes, a start
    // above 64 bits, a height and rights above 8 bits, a deadline above 64 bits, a group above 64 bits
    [withWords(edit, { 0: 'f'.repeat(32) + words[0].slice(32) }), unusual], [withWords(edit, { 1: 'f'.repeat(32) + words[1].slice(32) }), unusual],
    [withWords(edit, { 4: 'ff' + words[4].slice(2) }), unusual], [withWords(edit, { 5: w(1n << 64n) }), unusual],
    [withWords(edit, { 6: w(256) }), unusual], [withWords(edit, { 7: w(256 + 24) }), unusual], [withWords(edit, { 10: w(1n << 128n) }), unusual],
    [withWords(edit, { 11: w(1n << 64n) }), unusual], [withWords(retire, { 4: w(1n << 64n) }), unusual],
    [withWords(retire, { 0: w(1n << 128n) }), unusual], [withWords(retire, { 1: w((1n << 64n) + 2n) }), unusual], [withWords(retire, { 3: w(1n << 128n) }), unusual],
    // a key that names no kind and is not empty, and a removal that comes with a proof of a key
    [withWords(edit, { 2: w(0) }), unusual], [withWords(cases.editRemove.data, { 7: w(1) }), unusual],
    [withWords(edit, { 2: w(0), 3: w(0), 4: w(0), 7: w(0) }), unusual],
  ]
  for (const [i, [data, words]] of bad.entries()) {
    const to = data.startsWith(retire.slice(0, 10)) ? MEMBER : cases.editAdd.to.toLowerCase()
    refuses(() => describe({ chain: CHAIN, to, data }), words, `alone ${i}`)
    refuses(() => describe(batchCall(part(MEMBER, data))), words, `in a batch ${i}`)
    refuses(() => describe(batchCall(part(MEMBER, retire), part(MEMBER, data))), words, `second in a batch ${i}`)
  }
  // what the moved part would have hidden: the page read the deadline of the year 2100
  assert.equal(far > DEADLINE, true)
  // and the same bytes written the usual way are read, alone and in a batch
  assert.equal(describe({ chain: CHAIN, to: MEMBER, data: edit }).deadline, DEADLINE)
  assert.equal(describe(batchCall(part(MEMBER, edit), part(MEMBER, retire))).deadline, DEADLINE)
  // a removal with an empty proof is the usual way
  assert.equal(describe(callOf('editRemove')).lines.length, 1)
})

test('a target is one of Safe’s own Safes, a signer contract of the pinned code, or Safe’s batch contract: by its code', () => {
  const safe = { address: SAFE, is: 'safe' }
  assert.equal(checkTarget(safe, SAFE_PROXY_CODE, SINGLETON_SLOT), `${SAFE} is a Safe, version 1.4.1.`)
  assert.equal(checkTarget(safe, SAFE_PROXY_CODE.toUpperCase().replace('0X', '0x'), SINGLETON_SLOT.toUpperCase().replace('0X', '0x')), `${SAFE} is a Safe, version 1.4.1.`)
  // every release the page knows: two proxies, four addresses of Safe's code (each release as Safe
  // and as SafeL2); the version is that of the code the Safe runs, also where it kept its proxy and
  // moved to the later release
  assert.deepEqual(Object.keys(PROXY).sort(), ['1.4.1', '1.5.0'])
  assert.deepEqual(Object.values(SAFE_SINGLETONS).sort(), ['1.4.1', '1.4.1', '1.5.0', '1.5.0'])
  for (const [address, version] of Object.entries(SAFE_SINGLETONS))
    for (const code of Object.values(PROXY)) assert.equal(checkTarget(safe, code, slotOf(address)), `${SAFE} is a Safe, version ${version}.`)
  const unknown = /is not a Safe this page knows\. It sends only to a Safe made by one of Safe’s own factories, of version 1\.4\.1 or 1\.5\.0\.$/
  refuses(() => checkTarget(safe, '0x', SINGLETON_SLOT), /no contract at/)
  refuses(() => checkTarget(safe, undefined, SINGLETON_SLOT), /no contract at/)
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE + '00', SINGLETON_SLOT), unknown)
  refuses(() => checkTarget(safe, '0x6080', SINGLETON_SLOT), unknown)
  // release 1.3.0: its proxy, its code, and either with a part the page knows
  refuses(() => checkTarget(safe, PROXY_130, slotOf(SINGLETON_130)), unknown)
  refuses(() => checkTarget(safe, PROXY_130, SINGLETON_SLOT), unknown)
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE, slotOf(SINGLETON_130)), unknown)
  for (const address of ['0x69f4d1788e39c87893c980c06edf4b7f686e2938', '0x3e5c63644e683549055b9be8653de26e0b4cd36e', '0xfb1bffc9d739b8d520daf37df666da4c687191ea'])
    refuses(() => checkTarget(safe, SAFE_PROXY_CODE, slotOf(address)), unknown)
  // Safe's proxy in front of other code: an earlier release (1.1.1), another contract, nothing
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE, slotOf('0x34cfac646f301356faa8b21e94227e3583fe3f5f')), unknown)
  refuses(() => checkTarget(safe, SAFE_PROXY_CODE, slotOf(OTHER)), unknown)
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

test('the sender is an ordinary account: no code, or only a pointer to code; an answer that is no code is no check', () => {
  checkSender('0x')
  checkSender('0xef0100' + 'ab'.repeat(20))
  checkSender('0xEF0100' + 'AB'.repeat(20))
  const contract = /^This account is a contract account\. This page sends from an ordinary account only\.$/
  refuses(() => checkSender('0x6080604052'), contract)
  refuses(() => checkSender('0xef0100' + 'ab'.repeat(21)), contract)
  for (const answer of [null, undefined, '', 'none', '0x1', 0, {}, []]) refuses(() => checkSender(answer), /^This page could not check this account through your wallet\. It sends nothing from an account it could not check\.$/)
})

test('whether a Safe would run its call well: only the one word for true passes', () => {
  checkRan(TRUE)
  refuses(() => checkRan(FALSE), /^This page doesn’t send this transaction: it would run, but what it does inside the Safe would fail, and the Safe would still use its transaction number, and pay the fee where one is signed\.$/)
  for (const answer of ['0x', '0x1', '0x01', TRUE + '00', '0x' + '0'.repeat(63) + '2', 'true', true, 1, null, undefined])
    refuses(() => checkRan(answer), /^The network didn’t confirm that this transaction would succeed, so this page doesn’t send it\./)
})

test('how a sent transaction ended, by its receipt: a Safe’s own event says whether its call went well', () => {
  const safe = { kind: 'safe', target: SAFE }
  const log = (address, topic) => ({ address, topics: [topic, '0x' + 'ab'.repeat(32)], data: '0x' + '0'.repeat(64) })
  const good = /^It is in a block, and it succeeded\. Your Winterlock wallet shows the outcome/
  const inside = /^It is in a block, but what it does inside the Safe failed\. The Safe used its transaction number, and paid the fee where one was signed\. Check it in your Winterlock wallet\.$/
  const unsaid = /^It is in a block, but the receipt doesn’t say that the Safe ran it\. Check it in your Winterlock wallet\.$/
  const failed = /^It is in a block, but it failed: the network refused it, and the account that sent it paid the network fee\./
  const ended = (what, receipt) => plain(outcomeOf(what, receipt))
  assert.match(ended(safe, { status: '0x1', logs: [log(SAFE, SAFE_EVENTS.success)] }).text, good)
  assert.equal(ended(safe, { status: '0x1', logs: [log(SAFE, SAFE_EVENTS.success)] }).ok, true)
  // as a node writes it: an address with capitals, other logs around it
  assert.equal(ended(safe, { status: '0x1', logs: [log(USDC, '0x' + 'dd'.repeat(32)), log(cases.payOwn.to, SAFE_EVENTS.success.toUpperCase().replace('0X', '0x')), log(USDC, '0x' + 'dd'.repeat(32))] }).ok, true)
  // the call inside the Safe failed: the status is good all the same
  assert.deepEqual([ended(safe, { status: '0x1', logs: [log(SAFE, SAFE_EVENTS.failure)] }).ok, ended(safe, { status: '0x1', logs: [log(SAFE, SAFE_EVENTS.failure)] }).text.match(inside) !== null], [false, true])
  // a good status without the Safe's event is not called a success: no logs, another contract's event of the same name, another event of the Safe
  for (const logs of [[], undefined, null, 'none', [log(OTHER, SAFE_EVENTS.success)], [log(SAFE, '0x' + 'dd'.repeat(32))], [{ address: SAFE, topics: [] }], [{ address: SAFE }], [null]]) {
    assert.match(ended(safe, { status: '0x1', logs }).text, unsaid)
    assert.equal(ended(safe, { status: '0x1', logs }).ok, false)
  }
  // the Safe's last such event is the transaction's own
  assert.equal(ended(safe, { status: '0x1', logs: [log(SAFE, SAFE_EVENTS.success), log(SAFE, SAFE_EVENTS.failure)] }).ok, false)
  assert.equal(ended(safe, { status: '0x1', logs: [log(SAFE, SAFE_EVENTS.failure), log(SAFE, SAFE_EVENTS.success)] }).ok, true)
  // failed as a whole
  assert.match(ended(safe, { status: '0x0', logs: [] }).text, failed)
  assert.equal(ended(safe, { status: '0x0', logs: [log(SAFE, SAFE_EVENTS.success)] }).ok, false)
  // a signer contract's call and a batch fail as a whole: the status says it
  for (const kind of ['signer', 'batch']) {
    assert.deepEqual([ended({ kind, target: MEMBER }, { status: '0x1', logs: [] }).ok, ended({ kind, target: MEMBER }, { status: '0x0', logs: [] }).ok], [true, false])
    assert.match(ended({ kind, target: MEMBER }, { status: '0x1' }).text, good)
  }
  // a receipt without a status the page can read
  for (const receipt of [{}, { status: 1 }, { status: '0x01' }, { status: 'success' }]) {
    assert.match(ended(safe, receipt).text, /^It is in a block, but this page can’t read how it ended\./)
    assert.equal(ended({ kind: 'signer', target: MEMBER }, receipt).ok, false)
  }
})

test('the time left of a signature, a wallet’s refusals and amounts, in plain words', () => {
  const now = (DEADLINE - 1800) * 1000
  assert.match(untilWords(DEADLINE, now).text, /^Valid until \d\d:\d\d.*: 30 minutes left\.$/)
  assert.equal(untilWords(DEADLINE, now).over, false)
  assert.match(untilWords(DEADLINE, (DEADLINE - 90) * 1000).text, /: 1 minute left\.$/)
  assert.match(untilWords(DEADLINE, (DEADLINE - 42) * 1000).text, /: 42 seconds left\.$/)
  // further off than a day: the day as well, and hours or days left; a time no clock shows: said so
  assert.match(untilWords(DEADLINE, (DEADLINE - 3 * 3600) * 1000).text, /^Valid until \d\d:\d\d.*: 3 hours left\.$/)
  const far = untilWords(DEADLINE, (DEADLINE - 5 * 86400 - 60) * 1000)
  assert.match(far.text, /2027.*: 5 days left\.$/)
  assert.equal(far.over, false)
  assert.deepEqual(plain(untilWords(Number(2n ** 64n - 1n), DEADLINE * 1000)), { over: false, text: 'Valid for longer than a clock can show.' })
  assert.match(untilWords(DEADLINE - 3 * 86400, DEADLINE * 1000).text, /^It was valid until .*2027.*\. That time is over/)
  assert.deepEqual([untilWords(DEADLINE, DEADLINE * 1000).over, untilWords(DEADLINE, (DEADLINE + 5) * 1000).over], [true, true])
  assert.match(untilWords(DEADLINE, DEADLINE * 1000).text, /That time is over: sign it again in your wallet\.$/)
  assert.equal(walletError({ code: 4001, message: 'User rejected the request.' }), 'You declined in your wallet. Nothing was sent.')
  assert.match(walletError({ code: 4902 }), /doesn’t know this network yet/)
  assert.match(walletError({ code: -32002 }), /waiting for you/)
  assert.equal(walletError({ message: 'insufficient funds for gas\nat x (y.js:1)' }), 'Your wallet answered: insufficient funds for gas')
  assert.equal(walletError(null), 'Your wallet gave no answer.')
  assert.deepEqual([eth(0n), eth(1n), eth(10n ** 18n), eth(12n * 10n ** 18n + 5n * 10n ** 17n)], ['0', '0.000000000000000001', '1', '12.5'])
  assert.deepEqual([networkName(84532), networkName(421614), networkName(11155111), networkName(1)], ['Base Sepolia', 'Arbitrum Sepolia', 'Sepolia', 'the network with chain id 1'])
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
  /** Like a browser: a click on a disabled button reaches nobody. Returns whether it was heard. */
  fire(type) {
    if (type === 'click' && this.disabled) return false
    this.force(type)
    return true
  }
  /** What hears the event, whatever the element's state: as if the press got through. */
  force(type) {
    for (const f of this.listeners[type] ?? []) f({ preventDefault() {} })
  }
}

/** A wallet that announces itself, answering from `answers` (a value, or a function of the
 * params, which may answer later); what it was asked, in order, is in `asked`. */
function wallet(answers = {}, info = {}) {
  const asked = []
  const all = {
    eth_requestAccounts: [ACCOUNT],
    // the account it names stays the one it connected with
    eth_accounts: (params) => (typeof all.eth_requestAccounts === 'function' ? all.eth_requestAccounts(params) : all.eth_requestAccounts),
    eth_chainId: '0x' + CHAIN.toString(16),
    eth_getCode: ([address]) => (address === SAFE ? SAFE_PROXY_CODE : address === MEMBER ? SIGNER_CODE : address === BATCHER ? '0x6080' : '0x'),
    eth_getStorageAt: SINGLETON_SLOT,
    eth_estimateGas: '0x186a0',
    eth_call: TRUE,
    // the Safe holds 1 ETH, and the network's gas price is 1 gwei
    eth_getBalance: '0xde0b6b3a7640000',
    eth_gasPrice: '0x3b9aca00',
    eth_sendTransaction: HASH,
    eth_getTransactionReceipt: null,
    ...answers,
  }
  return {
    asked,
    sent: () => asked.filter((a) => a.method === 'eth_sendTransaction'),
    /** the names of what it was asked from the `from`-th request on */
    methods: (from = 0) => asked.slice(from).map((a) => a.method),
    detail: {
      info: { uuid: info.uuid ?? 'u-1', name: info.name ?? 'Other Wallet', rdns: info.rdns ?? 'example.other' },
      provider: {
        async request({ method, params }) {
          asked.push({ method, params })
          if (!(method in all)) throw Object.assign(new Error(`no such method ${method}`), { code: -32601 })
          const a = typeof all[method] === 'function' ? await all[method](params) : all[method]
          if (a instanceof Error) throw a
          return a
        },
      },
    },
  }
}

/** An answer that comes when the test lets it: `p` for the wallet, `open(value)` to give it. */
function gate() {
  let open
  const p = new Promise((r) => (open = r))
  return { p, open }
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
    for (let i = 0; i < 30; i++) await new Promise((r) => setImmediate(r))
  }
  await settle()
  const $ = (name) => els.find((e) => e.name === name)
  return {
    $, missing, clock, location, replaced, settle,
    /** whether every element shown for `name` is visible: itself and what it sits in */
    shown: (name) => els.filter((e) => e.shows.includes(name)).every((e) => !e.hidden),
    text: (name) => $(name).textContent,
    items: (name) => $(name).children.map((c) => c.textContent),
    /** a click as a browser gives it: none on a disabled button. Returns whether it was heard. */
    async click(el) {
      const heard = (typeof el === 'string' ? $(el) : el).fire('click')
      await settle()
      return heard
    },
    /** a press that gets through whatever the button's state: what the page itself does with it */
    async press(name) {
      $(name).force('click')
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
    /** a wallet that announces itself after the page has opened */
    async announce(w) {
      for (const f of listeners['eip6963:announceProvider'] ?? []) f({ detail: w.detail })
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

/** What a wallet is asked for a Safe's transaction once it is connected and on the network, in
 * order: the sender's code, the Safe's code and the code it runs, the gas, the Safe's own answer,
 * and the network once more. */
const SAFE_CHECKS = ['eth_getCode', 'eth_getCode', 'eth_getStorageAt', 'eth_estimateGas', 'eth_call', 'eth_chainId']
/** the same for a Safe's transaction signed with a fee in ETH: the Safe's balance and the network's gas price before the last */
const FEE_CHECKS = [...SAFE_CHECKS.slice(0, -1), 'eth_getBalance', 'eth_gasPrice', 'eth_chainId']
const CONNECT = ['eth_requestAccounts', 'eth_chainId', ...SAFE_CHECKS]
const PRESS = ['eth_accounts', 'eth_chainId', ...SAFE_CHECKS]
/** a receipt's log of the Safe */
const safeLog = (topic) => ({ address: SAFE, topics: [topic, '0x' + 'ab'.repeat(32)], data: '0x' + '0'.repeat(64) })
const SUCCESS_RECEIPT = { status: '0x1', logs: [safeLog(SAFE_EVENTS.success)] }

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
  assert.match(p.text('fee'), /^The Safe pays a fee in ETH to 0xfee0[0-9a-f]{36}: about 0\.0000000000001 ETH\./)
  assert.equal(p.shown('deadline'), false)
  assert.equal(p.text('size'), `${(cases.payRelayed.data.length - 2) / 2} bytes`)
  assert.deepEqual([p.shown('wallets'), p.shown('no-wallet'), p.shown('connected'), p.shown('over')], [true, false, false, false])
  assert.deepEqual(p.$('wallet-list').children.map((b) => b.textContent), ['Other Wallet'])
  // nothing is asked of a wallet before the person chooses it, and the button can't send
  assert.deepEqual([w.asked, ours.asked], [[], []])
  assert.equal(p.$('send').disabled, true)
  assert.equal(await p.click('send'), false)
  await p.press('send')
  assert.deepEqual([w.asked, ours.asked], [[], []])
  assert.deepEqual(p.missing, [])
})

test('a fee with no fixed amount is shown on the page, and a payment without a fee shows none', async () => {
  const p = await open({ hash: link('payFeeTokenOpen'), wallets: [wallet()] })
  assert.equal(p.shown('fee'), true)
  assert.equal(p.text('fee'), `The Safe pays a fee in the token ${USDC} to ${RECEIVER}. No amount is fixed: the Safe pays for the gas the transaction uses, at 3 of the token’s smallest unit for each unit of gas.`)
  const inEth = await open({ hash: link('payFeeOpen'), wallets: [wallet()] })
  assert.deepEqual([inEth.shown('fee'), /^The Safe pays a fee in ETH to the account that sends it\. No amount is fixed/.test(inEth.text('fee'))], [true, true])
  const none = await open({ hash: link('payOwn'), wallets: [wallet()] })
  assert.equal(none.shown('fee'), false)
})

test('the chosen wallet: its account, the checks through it, then the exact call and nothing else', async () => {
  const w = wallet()
  const p = await open({ hash: link('payRelayed'), wallets: [w] })
  await p.choose()
  // signed with a fee in ETH: the Safe's balance is among the checks
  const CONNECT = ['eth_requestAccounts', 'eth_chainId', ...FEE_CHECKS]
  const PRESS = ['eth_accounts', 'eth_chainId', ...FEE_CHECKS]
  assert.deepEqual(w.methods(), CONNECT)
  assert.deepEqual(plain(w.asked[7].params), [SAFE, 'latest'])
  const tx = { from: ACCOUNT, to: SAFE, data: cases.payRelayed.data, value: '0x0' }
  // 100,000 and a quarter, and 30,000: room for the Safe's own bookkeeping
  const gas = '0x' + (155000).toString(16)
  assert.deepEqual(plain(w.asked[2].params), [ACCOUNT, 'latest'])
  assert.deepEqual(plain(w.asked[3].params), [SAFE, 'latest'])
  assert.deepEqual(plain(w.asked[4].params), [SAFE, '0x0', 'latest'])
  assert.deepEqual(plain(w.asked[5].params), [tx])
  // the Safe's own answer is asked for the exact call, from the account, with the gas that is sent
  assert.deepEqual(plain(w.asked[6].params), [{ ...tx, gas }, 'latest'])
  assert.deepEqual([p.shown('wallets'), p.shown('connected')], [false, true])
  assert.deepEqual([p.text('wallet-name'), p.text('account')], ['Other Wallet', ACCOUNT])
  assert.deepEqual(p.items('checks'), ['Your wallet is on Base Sepolia.', `${SAFE} is a Safe, version 1.4.1.`])
  assert.match(p.text('status'), /^Checked: the network expects it to succeed\. It takes about 100,000 units of gas/)
  assert.equal(p.$('send').disabled, false)
  assert.deepEqual(w.sent(), [])

  // the press: every check again, then the one request to send
  assert.equal(await p.click('send'), true)
  assert.deepEqual(w.methods(CONNECT.length), [...PRESS, 'eth_sendTransaction'])
  // the request names the network: a wallet moved to another one meanwhile refuses it
  assert.deepEqual(plain(w.sent().map((a) => a.params)), [[{ ...tx, gas, chainId: '0x14a34' }]])
  assert.deepEqual([p.shown('sent'), p.shown('connected')], [true, false])
  assert.equal(p.text('hash'), HASH)
  assert.match(p.text('outcome'), /^Sent\. Waiting/)
  // a second press sends nothing more: the button is off, and a press that got through would do nothing
  assert.equal(p.$('send').disabled, true)
  assert.equal(await p.click('send'), false)
  await p.press('send')
  assert.equal(w.sent().length, 1)
  assert.equal(w.asked.length, CONNECT.length + PRESS.length + 1)
  assert.deepEqual(p.missing, [])
})

test('after sending: how it ended, by the receipt; for a Safe by the Safe’s own event in it', async () => {
  const ends = [
    [SUCCESS_RECEIPT, /it succeeded\. Your Winterlock wallet shows the outcome/, false],
    // a fee was signed and the call inside the Safe failed: the status is good all the same
    [{ status: '0x1', logs: [safeLog(SAFE_EVENTS.failure)] }, /^It is in a block, but what it does inside the Safe failed\. The Safe used its transaction number, and paid the fee where one was signed\./, true],
    // a good status and no word of the Safe: not called a success
    [{ status: '0x1', logs: [] }, /^It is in a block, but the receipt doesn’t say that the Safe ran it\./, true],
    [{ status: '0x1' }, /^It is in a block, but the receipt doesn’t say that the Safe ran it\./, true],
    [{ status: '0x1', logs: [{ ...safeLog(SAFE_EVENTS.success), address: OTHER }] }, /the receipt doesn’t say that the Safe ran it/, true],
    [{ status: '0x0', logs: [] }, /but it failed: the network refused it/, true],
  ]
  for (const [answer, words, warn] of ends) {
    let receipt = null
    const w = wallet({ eth_getTransactionReceipt: () => receipt })
    const p = await open({ hash: link('payRelayed'), wallets: [w] })
    await p.choose()
    await p.click('send')
    await p.later()
    assert.match(p.text('outcome'), /^Sent\. Waiting/)
    assert.equal(p.$('outcome').classes.has('send-warn'), false)
    receipt = answer
    await p.later()
    assert.match(p.text('outcome'), words)
    assert.equal(p.text('outcome').includes('succeeded'), !warn)
    assert.equal(p.$('outcome').classes.has('send-warn'), warn)
    assert.equal(p.text('hash'), HASH)
  }
  // a management call fails as a whole: its status is the answer
  for (const [status, words, warn] of [['0x1', /it succeeded\. Your Winterlock wallet shows the outcome/, false], ['0x0', /but it failed/, true]]) {
    const w = wallet({ eth_getTransactionReceipt: { status, logs: [] } })
    const p = await open({ hash: link('editAdd'), wallets: [w] })
    await p.choose()
    await p.click('send')
    await p.later()
    assert.match(p.text('outcome'), words)
    assert.equal(p.$('outcome').classes.has('send-warn'), warn)
  }
})

test('a target that is not what it should be: said, and never sent, whatever is pressed', async () => {
  const bad = [
    [{ eth_getCode: ([a]) => (a === SAFE ? '0x6080604052' : '0x') }, /is not a Safe this page knows/],
    [{ eth_getCode: () => '0x' }, /There is no contract at/],
    [{ eth_getStorageAt: slotOf('0x34cfac646f301356faa8b21e94227e3583fe3f5f') }, /is not a Safe this page knows/],
    [{ eth_getCode: ([a]) => (a === ACCOUNT ? '0x6080604052' : SAFE_PROXY_CODE) }, /^This account is a contract account\. This page sends from an ordinary account only\.$/],
  ]
  for (const [answers, words] of bad) {
    const w = wallet(answers)
    const p = await open({ hash: link('payOwn'), wallets: [w] })
    await p.choose()
    assert.match(p.text('status'), words)
    assert.equal(p.$('status').classes.has('send-warn'), true)
    assert.equal(p.$('send').disabled, true)
    assert.equal(await p.click('send'), false)
    await p.press('send')
    assert.deepEqual(w.sent(), [])
    assert.equal(w.asked.some((a) => a.method === 'eth_estimateGas' || a.method === 'eth_call'), false)
  }
})

test('a Safe of Safe’s other release is checked and sent like the wallet’s own; one of release 1.3.0 is not sent to', async () => {
  const w = wallet({ eth_getCode: ([a]) => (a === SAFE ? PROXY['1.5.0'] : '0x'), eth_getStorageAt: slotOf('0xff51a5898e281db6dfc7855790607438df2ca44b') })
  const p = await open({ hash: link('swapOwner'), wallets: [w] })
  await p.choose()
  assert.deepEqual(p.items('checks'), ['Your wallet is on Base Sepolia.', `${SAFE} is a Safe, version 1.5.0.`])
  await p.click('send')
  assert.equal(w.sent().length, 1)

  const old = wallet({ eth_getCode: ([a]) => (a === SAFE ? PROXY_130 : '0x'), eth_getStorageAt: slotOf(SINGLETON_130) })
  const q = await open({ hash: link('swapOwner'), wallets: [old] })
  await q.choose()
  assert.equal(q.text('status'), `${SAFE} is not a Safe this page knows. It sends only to a Safe made by one of Safe’s own factories, of version 1.4.1 or 1.5.0.`)
  assert.equal(q.$('send').disabled, true)
  await q.press('send')
  assert.deepEqual(old.sent(), [])
})

test('a management call: its signer contract checked, a batch’s every target', async () => {
  const w = wallet()
  const p = await open({ hash: link('batch'), wallets: [w] })
  assert.equal(p.text('target-kind'), 'Safe’s batch contract')
  assert.equal(p.items('does').length, 3)
  await p.choose()
  assert.deepEqual(plain(w.asked.filter((a) => a.method === 'eth_getCode').map((a) => a.params[0])), [ACCOUNT, BATCHER, MEMBER])
  // no Safe in it: no storage read, and no answer of a Safe asked
  assert.equal(w.asked.some((a) => a.method === 'eth_getStorageAt' || a.method === 'eth_call'), false)
  assert.deepEqual(p.items('checks'), ['Your wallet is on Base Sepolia.', 'The batch goes through Safe’s own batch contract.', `${MEMBER} is a Winterlock signer contract.`])
  assert.equal(p.$('send').disabled, false)
  // a contract of another code where the signer contract should be
  const other = wallet({ eth_getCode: ([a]) => (a === MEMBER ? SAFE_PROXY_CODE : a === BATCHER ? '0x6080' : '0x') })
  const q = await open({ hash: link('editAdd'), wallets: [other] })
  await q.choose()
  assert.match(q.text('status'), /is not a Winterlock signer contract/)
  assert.equal(q.$('send').disabled, true)
})

test('a manager key on the page: its line is a warning, like a change of a Safe’s owners', async () => {
  const p = await open({ hash: link('editManager'), wallets: [wallet()] })
  assert.deepEqual(p.items('does'), [`It puts the key ${MANAGER_KEY} in row 1 of group 0 of this signer contract.`, 'This key adds and removes every other key. Whoever holds it controls the wallet.'])
  assert.deepEqual(p.$('does').children.map((c) => c.className), ['', 'send-warn'])
  const q = await open({ hash: link('editAdd'), wallets: [wallet()] })
  assert.deepEqual(q.$('does').children.map((c) => c.className), ['', ''])
})

test('a transaction the network expects to fail is not sent; the network’s answer is shown', async () => {
  const w = wallet({ eth_estimateGas: Object.assign(new Error('execution reverted: GS026'), { code: 3 }) })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  assert.equal(p.text('status'), 'The network didn’t confirm that this transaction would succeed, so this page doesn’t send it. It may be sent already, the Safe may have run another transaction in its place, or a signature may be missing. The answer was: execution reverted: GS026')
  assert.equal(p.$('send').disabled, true)
  assert.equal(await p.click('send'), false)
  await p.press('send')
  assert.deepEqual(w.sent(), [])
  // an estimate that is no number is no estimate
  for (const answer of ['0x', null, 100000, 'lots']) {
    const odd = wallet({ eth_estimateGas: answer })
    const q = await open({ hash: link('payOwn'), wallets: [odd] })
    await q.choose()
    assert.match(q.text('status'), /^The network didn’t confirm that this transaction would succeed, so this page doesn’t send it\.[^:]*$/)
    assert.equal(q.$('send').disabled, true)
  }
})

test('a Safe that holds too little ETH for what it sends and the fee it signed is not sent to', async () => {
  // what is read: the ETH that leaves the Safe, and the fee's fixed part at the signed price
  assert.deepEqual(read('payRelayed').holds, { value: String(10n ** 14n), baseGas: '40000', gasPrice: '1' })
  assert.deepEqual(read('safeBatchFee').holds, { value: String(10n ** 14n), baseGas: '40000', gasPrice: '1' })
  assert.deepEqual(read('payFeeOpen').holds, { value: String(10n ** 14n), baseGas: '0', gasPrice: '2000000000' })
  // no fee, or a fee in a token: nothing to check
  assert.deepEqual([read('payOwn').holds, read('payFeeToken').holds, read('safeBatch').holds, read('cancel').holds], [null, null, null, null])
  const hex = (n) => '0x' + n.toString(16)
  const holds = { value: 10n ** 14n, baseGas: 40000n, gasPrice: 1n }
  checkHolds(holds, hex(10n ** 14n + 40000n), undefined)
  refuses(() => checkHolds(holds, hex(10n ** 14n + 39999n), undefined), /the Safe holds less ETH than it sends and pays as its fee/)
  // the lower of the signed price and the network's counts, and the signed one where the wallet names none
  const priced = { value: 0n, baseGas: 100000n, gasPrice: 100n * 10n ** 9n }
  checkHolds(priced, hex(10n ** 14n), hex(10n ** 9n))
  refuses(() => checkHolds(priced, hex(10n ** 14n - 1n), hex(10n ** 9n)), /holds less ETH/)
  for (const price of [undefined, null, '0x', 'fast', hex(10n ** 12n)]) refuses(() => checkHolds(priced, hex(10n ** 14n), price), /holds less ETH/)
  // an answer that is no balance is no check
  for (const balance of [undefined, null, '', '0x', '12', 12]) refuses(() => checkHolds(holds, balance, undefined), /could not read the Safe’s balance/)

  // on the page: said, Send stays off, and a press that got through sends nothing
  const poor = wallet({ eth_getBalance: hex(10n ** 14n + 39999n) })
  const p = await open({ hash: link('payRelayed'), wallets: [poor] })
  await p.choose()
  assert.equal(p.text('status'), 'This page doesn’t send this transaction: the Safe holds less ETH than it sends and pays as its fee. It would fail, and the account that sends it would pay the network fee.')
  assert.deepEqual([p.$('status').classes.has('send-warn'), p.$('send').disabled], [true, true])
  await p.press('send')
  assert.deepEqual(poor.sent(), [])
  // enough by a wei, and a wallet that names no gas price: checked, and sent
  const enough = wallet({ eth_getBalance: hex(10n ** 14n + 40000n), eth_gasPrice: Object.assign(new Error('no such method'), { code: -32601 }) })
  const q = await open({ hash: link('payRelayed'), wallets: [enough] })
  await q.choose()
  assert.match(q.text('status'), /^Checked: the network expects it to succeed/)
  assert.equal(await q.click('send'), true)
  assert.equal(enough.sent().length, 1)
  // a payment without a fee asks for no balance
  const none = wallet()
  const r = await open({ hash: link('payOwn'), wallets: [none] })
  await r.choose()
  assert.equal(none.asked.some((a) => a.method === 'eth_getBalance' || a.method === 'eth_gasPrice'), false)
  // the balance falls between the check and the press: the press finds it
  let spent = false
  const falls = wallet({ eth_getBalance: () => (spent ? '0x0' : hex(10n ** 18n)) })
  const t = await open({ hash: link('payRelayed'), wallets: [falls] })
  await t.choose()
  assert.equal(t.$('send').disabled, false)
  spent = true
  await t.click('send')
  assert.match(t.text('status'), /the Safe holds less ETH/)
  assert.deepEqual(falls.sent(), [])
})

test('a Safe transaction whose call inside the Safe would fail is not sent, though the network would take it', async () => {
  // signed with a fee: the gas estimate passes, and the Safe answers false
  const w = wallet({ eth_call: FALSE })
  const p = await open({ hash: link('payRelayed'), wallets: [w] })
  await p.choose()
  assert.deepEqual(w.methods(), CONNECT.slice(0, -1))
  assert.equal(p.text('status'), 'This page doesn’t send this transaction: it would run, but what it does inside the Safe would fail, and the Safe would still use its transaction number, and pay the fee where one is signed.')
  assert.deepEqual([p.$('status').classes.has('send-warn'), p.$('send').disabled], [true, true])
  assert.equal(p.text('status').includes('expects it to succeed'), false)
  assert.equal(await p.click('send'), false)
  await p.press('send')
  assert.deepEqual(w.sent(), [])
  // the Safe's call refused as a whole: like a gas estimate that fails
  const reverts = wallet({ eth_call: Object.assign(new Error('execution reverted: GS013'), { code: 3 }) })
  const q = await open({ hash: link('payRelayed'), wallets: [reverts] })
  await q.choose()
  assert.match(q.text('status'), /^The network didn’t confirm that this transaction would succeed, so this page doesn’t send it\..* The answer was: execution reverted: GS013$/)
  assert.equal(q.$('send').disabled, true)
  // an answer that is neither true nor false
  for (const answer of ['0x', null, '0x01', TRUE + '00']) {
    const odd = wallet({ eth_call: answer })
    const r = await open({ hash: link('payRelayed'), wallets: [odd] })
    await r.choose()
    assert.match(r.text('status'), /^The network didn’t confirm that this transaction would succeed/)
    assert.equal(r.$('send').disabled, true)
    await r.press('send')
    assert.deepEqual(odd.sent(), [])
  }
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
  assert.equal(stays.asked.some((a) => a.method === 'eth_getCode'), false)
  assert.equal(q.$('send').disabled, true)

  const unknown = wallet({ eth_chainId: '0x1', wallet_switchEthereumChain: Object.assign(new Error('Unrecognized chain ID'), { code: 4902 }) })
  const r = await open({ hash: link('payOwn'), wallets: [unknown] })
  await r.choose()
  assert.match(r.text('status'), /doesn’t know this network yet/)

  // checked on one network, moved to another before the press: not sent, and not asked to switch back
  let now = '0x14a34'
  const moves = wallet({ eth_chainId: () => now, wallet_switchEthereumChain: null })
  const s = await open({ hash: link('payOwn'), wallets: [moves] })
  await s.choose()
  now = '0x1'
  await s.click('send')
  assert.match(s.text('status'), /changed its network/)
  assert.deepEqual(moves.sent(), [])
  assert.equal(moves.asked.some((a) => a.method === 'wallet_switchEthereumChain'), false)
  assert.equal(s.$('send').disabled, true)
})

test('the sender’s code is read on the call’s network, after the wallet has switched there', async () => {
  // the account is a contract on Base Sepolia only
  let chain = '0x1'
  const w = wallet({
    eth_chainId: () => chain, wallet_switchEthereumChain: () => ((chain = '0x14a34'), null),
    eth_getCode: ([a]) => (a === ACCOUNT ? (chain === '0x14a34' ? '0x6080604052' : '0x') : a === SAFE ? SAFE_PROXY_CODE : '0x'),
  })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  assert.deepEqual(w.methods(), ['eth_requestAccounts', 'eth_chainId', 'wallet_switchEthereumChain', 'eth_chainId', 'eth_getCode'])
  assert.deepEqual(plain(w.asked[4].params), [ACCOUNT, 'latest'])
  assert.match(p.text('status'), /^This account is a contract account/)
  assert.equal(p.$('send').disabled, true)
  await p.press('send')
  assert.deepEqual(w.sent(), [])
  // a wallet that gives no code for the account has not checked it
  for (const answer of [null, undefined, 'none', 0]) {
    const silent = wallet({ eth_getCode: ([a]) => (a === ACCOUNT ? answer : a === SAFE ? SAFE_PROXY_CODE : '0x') })
    const q = await open({ hash: link('payOwn'), wallets: [silent] })
    await q.choose()
    assert.equal(q.text('status'), 'This page could not check this account through your wallet. It sends nothing from an account it could not check.')
    assert.deepEqual([q.$('status').classes.has('send-warn'), q.$('send').disabled], [true, true])
    assert.equal(silent.asked.some((a) => a.method === 'eth_estimateGas'), false)
    await q.press('send')
    assert.deepEqual(silent.sent(), [])
  }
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
  // nothing is in flight any more: the button works again, and a press checks everything again
  assert.deepEqual([q.shown('sent'), q.$('send').disabled, q.$('other-wallet').disabled, q.$('another').disabled], [false, false, false, false])
  const before = atSend.asked.length
  await q.click('send')
  assert.deepEqual(atSend.methods(before), [...PRESS, 'eth_sendTransaction'])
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
  const asked = w.asked.length
  await p.press('send')
  assert.deepEqual([w.sent(), w.asked.length], [[], asked])

  const late = await open({ hash: link('editAdd'), wallets: [wallet()], now: DEADLINE + 60 })
  assert.deepEqual([late.shown('over'), late.shown('wallets'), late.$('send').disabled], [true, false, true])
  assert.equal(late.$('deadline').classes.has('send-warn'), true)

  // the time runs out during the checks at the press: nothing is sent
  const slow = wallet()
  const r = await open({ hash: link('editAdd'), wallets: [slow], now: DEADLINE - 600 })
  await r.choose()
  slow.detail.provider.request = ((request) => async (a) => {
    if (a.method === 'eth_estimateGas') r.clock.now = DEADLINE + 1
    return request(a)
  })(slow.detail.provider.request)
  await r.click('send')
  assert.equal(r.text('status'), 'The time for this transaction is over. Nothing was sent.')
  assert.deepEqual(slow.sent(), [])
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
  // a transaction for a network the page doesn't send on
  await p.paste(json('payOwn', { chainId: 1 }))
  assert.equal(p.text('problem'), 'This transaction is for the network with chain id 1. For now this page sends only on the test networks Base Sepolia, Arbitrum Sepolia and Sepolia.')
  assert.deepEqual([p.shown('problem'), p.shown('read')], [true, false])
  // then one it reads: the problem goes
  await p.paste(json('cancel'))
  assert.deepEqual([p.shown('problem'), p.shown('empty'), p.shown('read')], [false, false, true])
  assert.deepEqual(p.items('does'), ['A cancellation: it uses the Safe’s next transaction number and does nothing else.'])
  // "Read another transaction": the form again, and the link's transaction out of the address
  await p.click('another')
  assert.deepEqual([p.shown('empty'), p.shown('read')], [true, false])
  assert.deepEqual(plain(p.replaced), [[null, '', '/send/']])
  assert.deepEqual(w.asked, [])
  // a link for another network, opened as the page's own address
  const q = await open({ hash: link('payOwn', 1), wallets: [w] })
  assert.deepEqual([q.shown('problem'), q.shown('empty'), q.shown('read')], [true, true, false])
  assert.match(q.text('problem'), /^This transaction is for the network with chain id 1\./)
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
  assert.deepEqual(p.items('does'), ['A cancellation: it uses the Safe’s next transaction number and does nothing else.'])
  assert.deepEqual([p.shown('wallets'), p.shown('connected'), p.$('send').disabled], [true, false, true])
  assert.equal(await p.click('send'), false)
  await p.press('send')
  assert.deepEqual(w.sent(), [])
  // nothing of the first transaction's checks is left on the page
  assert.deepEqual([p.items('checks'), p.text('status')], [[], ''])
})

// ---- what happens at the same time ----

test('while the wallet’s confirmation is open nothing makes Send work again, and a press does nothing', async () => {
  const g = gate()
  const w = wallet({ eth_sendTransaction: () => g.p })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  assert.equal(await p.click('send'), true)
  assert.equal(p.text('status'), 'Waiting for you to confirm in your wallet…')
  assert.deepEqual([w.sent().length, p.$('send').disabled], [1, true])
  // another wallet announces itself while the first one waits for the person
  await p.announce(wallet({}, { uuid: 'u-9', name: 'Late Wallet', rdns: 'example.late' }))
  assert.equal(p.$('send').disabled, true)
  assert.equal(await p.click('send'), false)
  assert.equal(w.sent().length, 1)
  // nor is another wallet chosen or another transaction read while the wallet waits
  assert.deepEqual([p.$('other-wallet').disabled, p.$('another').disabled], [true, true])
  // and a press that got through all the same asks the wallet nothing
  const asked = w.asked.length
  await p.press('send')
  await p.press('other-wallet')
  await p.press('another')
  assert.deepEqual([w.sent().length, w.asked.length], [1, asked])
  assert.deepEqual([p.shown('connected'), p.shown('wallets'), p.shown('read'), p.text('account')], [true, false, true, ACCOUNT])
  g.open(HASH)
  await p.settle()
  assert.deepEqual([p.shown('sent'), p.text('hash'), w.sent().length], [true, HASH, 1])
  assert.equal(p.$('another').disabled, false)
})

test('a wallet that answers without a transaction hash may have sent it: the page doesn’t send it again', async () => {
  for (const answer of [null, undefined, '0x', '0x1234', { hash: HASH }]) {
    const w = wallet({ eth_sendTransaction: answer })
    const p = await open({ hash: link('payOwn'), wallets: [w] })
    await p.choose()
    await p.click('send')
    assert.equal(p.$('send').disabled, true)
    assert.equal(await p.click('send'), false)
    assert.equal(w.sent().length, 1)
    assert.equal(p.text('status'), 'Your wallet gave no transaction hash. Check in your wallet whether it was sent. This page doesn’t send it again.')
    assert.deepEqual([p.$('status').classes.has('send-warn'), p.shown('sent')], [true, false])
    assert.deepEqual([p.$('other-wallet').disabled, p.$('another').disabled], [true, false])
    await p.announce(wallet({}, { uuid: 'u-9', name: 'Late Wallet', rdns: 'example.late' }))
    assert.equal(p.$('send').disabled, true)
    const asked = w.asked.length
    await p.press('send')
    await p.press('other-wallet')
    // another link doesn't take the transaction's place either
    await p.hashChange(link('cancel'))
    assert.deepEqual(p.items('does'), [`The Safe pays 0.0001 ETH to ${TO}.`])
    assert.deepEqual([w.sent().length, w.asked.length, p.$('send').disabled], [1, asked, true])
    // the person asks for another transaction: the link that came meanwhile is it
    assert.equal(await p.click('another'), true)
    assert.deepEqual([p.shown('empty'), p.shown('read')], [false, true])
    assert.deepEqual(p.items('does'), ['A cancellation: it uses the Safe’s next transaction number and does nothing else.'])
    assert.deepEqual([p.shown('wallets'), p.$('send').disabled, w.sent().length], [true, true, 1])
  }
  // no link came: the form again
  const w = wallet({ eth_sendTransaction: null })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  await p.click('send')
  assert.equal(await p.click('another'), true)
  assert.deepEqual([p.shown('empty'), p.shown('read')], [true, false])
})

test('a wallet that answers the request to send with an error may have sent it: only the person’s own “no” makes Send work again', async () => {
  const errors = [
    [Object.assign(new Error('Internal JSON-RPC error.'), { code: -32603 }), 'Your wallet answered: Internal JSON-RPC error.'],
    [Object.assign(new Error('Request of type eth_sendTransaction already pending'), { code: -32002 }), 'Your wallet is waiting for you: open it and answer its request.'],
    [new Error('timeout'), 'Your wallet answered: timeout'],
    [Object.assign(new Error(''), { code: 4900 }), 'Your wallet gave no answer.'],
  ]
  for (const [error, words] of errors) {
    const w = wallet({ eth_sendTransaction: error })
    const p = await open({ hash: link('payOwn'), wallets: [w] })
    await p.choose()
    await p.click('send')
    assert.equal(p.text('status'), `${words} It may have sent the transaction all the same: check in your wallet. This page doesn’t send it again.`)
    assert.deepEqual([p.$('status').classes.has('send-warn'), p.shown('sent'), p.$('send').disabled], [true, false, true])
    // a second press sends no second transaction, and no other wallet is chosen
    assert.equal(await p.click('send'), false)
    await p.press('send')
    await p.press('other-wallet')
    assert.equal(w.sent().length, 1)
    assert.deepEqual([p.$('other-wallet').disabled, p.$('another').disabled], [true, false])
    // the person asks for another transaction: the form again
    assert.equal(await p.click('another'), true)
    assert.deepEqual([p.shown('empty'), p.shown('read')], [true, false])
  }
  // the person's own "no": nothing was sent, and Send works again with the checks as they were
  const no = wallet({ eth_sendTransaction: Object.assign(new Error('User rejected the request.'), { code: 4001 }) })
  const q = await open({ hash: link('payOwn'), wallets: [no] })
  await q.choose()
  await q.click('send')
  assert.equal(q.text('status'), 'You declined in your wallet. Nothing was sent.')
  assert.equal(q.$('send').disabled, false)
  assert.equal(await q.click('send'), true)
  assert.equal(no.sent().length, 2)
})

test('an answer that comes late from an earlier choice of wallet writes nothing: the account checked is the account that sends', async () => {
  // wallet One is chosen and is slow to connect; the person chooses wallet Two, which is checked;
  // then One names its account
  const g = gate()
  const one = wallet({ eth_requestAccounts: () => g.p }, { uuid: 'u-1', name: 'One' })
  const two = wallet({ eth_requestAccounts: [ACCOUNT2] }, { uuid: 'u-2', name: 'Two' })
  const p = await open({ hash: link('payOwn'), wallets: [one, two] })
  await p.choose(0)
  await p.click('other-wallet')
  await p.choose(1)
  assert.deepEqual([p.text('wallet-name'), p.text('account'), p.$('send').disabled], ['Two', ACCOUNT2, false])
  g.open([ACCOUNT])
  await p.settle()
  assert.deepEqual([p.text('wallet-name'), p.text('account'), p.$('send').disabled], ['Two', ACCOUNT2, false])
  assert.match(p.text('status'), /^Checked: the network expects it to succeed/)
  // One was asked nothing after its late answer
  assert.deepEqual(one.methods(), ['eth_requestAccounts'])
  await p.click('send')
  assert.deepEqual(plain(two.sent().map((a) => a.params[0].from)), [ACCOUNT2])
  assert.deepEqual(one.sent(), [])
})

test('a run of the checks that a later run has replaced doesn’t make Send work', async () => {
  // the first run waits for the gas estimate with an ordinary account; the second run, of the same
  // wallet, finds a contract account and refuses it; then the first run's estimate comes
  const g = gate()
  let n = 0
  let account = ACCOUNT
  const w = wallet({
    eth_requestAccounts: () => [account], eth_estimateGas: () => (n++ === 0 ? g.p : '0x186a0'),
    eth_getCode: ([a]) => (a === ACCOUNT2 ? '0x6080604052' : a === SAFE ? SAFE_PROXY_CODE : '0x'),
  })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  await p.click('other-wallet')
  account = ACCOUNT2
  await p.choose()
  assert.match(p.text('status'), /^This account is a contract account/)
  assert.deepEqual([p.text('account'), p.$('send').disabled], [ACCOUNT2, true])
  const asked = w.asked.length
  g.open('0x186a0')
  await p.settle()
  assert.match(p.text('status'), /^This account is a contract account/)
  assert.deepEqual([p.text('account'), p.$('send').disabled, w.asked.length], [ACCOUNT2, true, asked])
  assert.equal(await p.click('send'), false)
  await p.press('send')
  assert.deepEqual(w.sent(), [])

  // the same with a failure that comes late: it is not shown over the later run's result
  const h = gate()
  let m = 0
  const v = wallet({ eth_estimateGas: () => (m++ === 0 ? h.p : '0x186a0') })
  const q = await open({ hash: link('payOwn'), wallets: [v] })
  await q.choose()
  await q.click('other-wallet')
  await q.choose()
  assert.equal(q.$('send').disabled, false)
  h.open(Object.assign(new Error('execution reverted'), { code: 3 }))
  await q.settle()
  assert.match(q.text('status'), /^Checked: the network expects it to succeed/)
  assert.equal(q.$('send').disabled, false)

  // and a transaction read in the meantime is not checked by the earlier one's answers
  const k = gate()
  const u = wallet({ eth_requestAccounts: () => k.p })
  const r = await open({ hash: link('payOwn'), wallets: [u] })
  await r.choose()
  await r.hashChange(link('cancel'))
  k.open([ACCOUNT])
  await r.settle()
  assert.deepEqual([r.shown('wallets'), r.shown('connected'), r.$('send').disabled, u.methods()], [true, false, true, ['eth_requestAccounts']])
})

test('a wallet that leaves the network during the checks: what was read is not trusted, and nothing is sent', async () => {
  // the wallet moves to another network while the Safe is checked, and is back before the press
  let chain = '0x14a34'
  const w = wallet({
    eth_chainId: () => chain,
    eth_getCode: ([a]) => {
      if (a === SAFE) chain = '0x1'
      return a === SAFE ? SAFE_PROXY_CODE : '0x'
    },
  })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  assert.equal(p.$('send').disabled, true)
  chain = '0x14a34'
  assert.equal(await p.click('send'), false)
  await p.press('send')
  assert.deepEqual(w.sent(), [])
  assert.equal(p.text('status'), 'Your wallet left Base Sepolia during the checks. Switch it there, then choose it again.')
  assert.equal(p.$('status').classes.has('send-warn'), true)
  // and the page doesn't go on saying that the wallet is on the network, or what it found there
  assert.deepEqual(p.items('checks'), [])
  // the network was asked once more as the last of the checks
  assert.deepEqual(w.methods(), CONNECT)

  // the same at the press: checked well, then the wallet leaves during the second round of checks
  let now = '0x14a34'
  let leave = false
  const v = wallet({
    eth_chainId: () => now,
    eth_estimateGas: () => {
      if (leave) now = '0x1'
      return '0x186a0'
    },
  })
  const q = await open({ hash: link('payOwn'), wallets: [v] })
  await q.choose()
  assert.equal(q.$('send').disabled, false)
  leave = true
  await q.click('send')
  assert.match(q.text('status'), /^Your wallet left Base Sepolia during the checks/)
  assert.deepEqual([v.sent(), q.$('send').disabled, q.shown('sent'), q.items('checks')], [[], true, false, []])
})

test('the press runs every check again, hours later as well, and sends only if all of them pass', async () => {
  const w = wallet()
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  const before = w.asked.length
  p.clock.now += 6 * 3600
  await p.click('send')
  assert.deepEqual(w.methods(before), [...PRESS, 'eth_sendTransaction'])
  const tx = { from: ACCOUNT, to: SAFE, data: cases.payOwn.data, value: '0x0' }
  // the two requests without a question of their own (the accounts, the network) carry no params
  assert.deepEqual(plain(w.asked.slice(before).map((a) => a.params ?? null)), [
    null, null, [ACCOUNT, 'latest'], [SAFE, 'latest'], [SAFE, '0x0', 'latest'], [tx], [{ ...tx, gas: '0x25d78' }, 'latest'], null, [{ ...tx, gas: '0x25d78', chainId: '0x14a34' }],
  ])

  // what changed between the check and the press, each found at the press: nothing is sent
  const changes = [
    // the Safe's code, and the code it runs
    [(on) => ({ eth_getCode: ([a]) => (a === SAFE ? (on() ? '0x6080604052' : SAFE_PROXY_CODE) : '0x') }), /is not a Safe this page knows/],
    [(on) => ({ eth_getCode: ([a]) => (a === SAFE && !on() ? SAFE_PROXY_CODE : '0x') }), /There is no contract at/],
    [(on) => ({ eth_getStorageAt: () => (on() ? slotOf(OTHER) : SINGLETON_SLOT) }), /is not a Safe this page knows/],
    // the account became a contract account, or the wallet names another account, or none
    [(on) => ({ eth_getCode: ([a]) => (a === SAFE ? SAFE_PROXY_CODE : a === ACCOUNT && on() ? '0x6080604052' : '0x') }), /^This account is a contract account/],
    [(on) => ({ eth_requestAccounts: () => [on() ? ACCOUNT2 : ACCOUNT] }), /^Your wallet now names another account, or none\. Choose the wallet again\.$/],
    [(on) => ({ eth_requestAccounts: () => (on() ? [] : [ACCOUNT]) }), /^Your wallet now names another account, or none/],
    [(on) => ({ eth_accounts: () => (on() ? null : [ACCOUNT]) }), /^Your wallet now names another account, or none/],
    // the transaction was sent by someone else in the meantime, or its call would fail now
    [(on) => ({ eth_estimateGas: () => (on() ? Object.assign(new Error('execution reverted: GS026'), { code: 3 }) : '0x186a0') }), /^The network didn’t confirm that this transaction would succeed.*GS026$/],
    [(on) => ({ eth_call: () => (on() ? FALSE : TRUE) }), /what it does inside the Safe would fail/],
    [(on) => ({ eth_chainId: () => (on() ? '0x1' : '0x14a34') }), /^Your wallet changed its network\. Choose it again\.$/],
  ]
  for (const [answers, words] of changes) {
    let changed = false
    const v = wallet(answers(() => changed))
    const q = await open({ hash: link('payRelayed'), wallets: [v] })
    await q.choose()
    assert.equal(q.$('send').disabled, false, String(words))
    changed = true
    assert.equal(await q.click('send'), true)
    assert.match(q.text('status'), words)
    assert.equal(q.$('status').classes.has('send-warn'), true)
    assert.deepEqual([v.sent(), q.shown('sent')], [[], false])
    // the list of what was found says nothing that this round didn't find: not that a Safe which is none now is one
    assert.equal(q.items('checks').some((line) => /is a Safe, version/.test(line)), !/Safe this page knows|no contract at|contract account|another account|changed its network/.test(q.text('status')))
    // a check that failed must pass again before the button works: choose the wallet again
    assert.deepEqual([q.$('send').disabled, q.$('other-wallet').disabled], [true, false])
    await q.press('send')
    assert.deepEqual(v.sent(), [])
  }

  // a signer contract that changed, in a batch
  let changed = false
  const v = wallet({ eth_getCode: ([a]) => (a === MEMBER ? (changed ? SIGNER_CODE.replace('47d22e63', '47d22e64') : SIGNER_CODE) : a === BATCHER ? '0x6080' : '0x') })
  const q = await open({ hash: link('batch'), wallets: [v], now: DEADLINE - 3600 })
  await q.choose()
  changed = true
  await q.click('send')
  assert.match(q.text('status'), /is not a Winterlock signer contract/)
  assert.deepEqual(v.sent(), [])
})

test('the result stays with its transaction: a link that changes during the confirmation, or after it, is not read', async () => {
  const g = gate()
  const w = wallet({ eth_sendTransaction: () => g.p, eth_getTransactionReceipt: SUCCESS_RECEIPT })
  const p = await open({ hash: link('payOwn'), wallets: [w] })
  await p.choose()
  await p.click('send')
  // the link's fragment changes while the wallet's confirmation is open
  await p.hashChange(link('swapOwner'))
  const pays = [`The Safe pays 0.0001 ETH to ${TO}.`]
  assert.deepEqual(p.items('does'), pays)
  assert.deepEqual([p.shown('connected'), p.shown('wallets'), p.$('send').disabled], [true, false, true])
  g.open(HASH)
  await p.settle()
  // what was sent is what the page shows above its hash
  assert.equal(w.sent()[0].params[0].data, cases.payOwn.data)
  assert.deepEqual([p.items('does'), p.shown('sent'), p.text('hash')], [pays, true, HASH])
  // and a link that changes while the result is shown is not read either
  await p.hashChange(link('cancel'))
  await p.later()
  assert.deepEqual([p.items('does'), p.shown('sent'), p.text('hash')], [pays, true, HASH])
  assert.match(p.text('outcome'), /it succeeded/)
  assert.deepEqual(p.shown('problem'), false)
  // until the person asks for another transaction: the link that came meanwhile, and nothing of the last one
  assert.equal(await p.click('another'), true)
  assert.deepEqual([p.shown('empty'), p.shown('read'), p.shown('sent'), p.text('hash'), p.text('outcome')], [false, true, false, '', ''])
  assert.deepEqual(p.items('does'), ['A cancellation: it uses the Safe’s next transaction number and does nothing else.'])
  await p.hashChange(link('cancel'))
  assert.deepEqual(p.items('does'), ['A cancellation: it uses the Safe’s next transaction number and does nothing else.'])
  assert.deepEqual([p.shown('wallets'), p.shown('sent'), p.$('send').disabled], [true, false, true])

  // declined in the wallet after the link changed: nothing was sent, and the new link is read
  const h = gate()
  const v = wallet({ eth_sendTransaction: () => h.p })
  const q = await open({ hash: link('payOwn'), wallets: [v] })
  await q.choose()
  await q.click('send')
  await q.hashChange(link('swapOwner'))
  assert.deepEqual(q.items('does'), pays)
  h.open(Object.assign(new Error('User rejected the request.'), { code: 4001 }))
  await q.settle()
  assert.deepEqual(q.items('does'), [`It changes who controls the Safe: the owner ${MEMBER} leaves, and ${NEW_OWNER} becomes an owner.`])
  assert.deepEqual([q.shown('wallets'), q.shown('connected'), q.shown('sent'), q.$('send').disabled], [true, false, false, true])
  await q.press('send')
  assert.equal(v.sent().length, 1)
})

test('the page’s words: plain ones, and none that say a contract account can’t send', () => {
  const texts = html.replace(/<style[\s\S]*?<\/style>/g, '') + script
  for (const phrase of ['out of date', 'cut off', 'uses up', 'no longer takes', 'Go on only with', 'finds its transaction only'])
    assert.equal(texts.includes(phrase), false, phrase)
  assert.equal(/contract account[^.]*\bcan(’|')?t\b/i.test(texts), false)
  // where the text to paste comes from, by the wallet's own names for the steps
  assert.match(html, /Under “Send it yourself”, choose “Prepare it for my account”, then “Copy all as text”\./)
  // the Safes the page knows, said the same way on the page and in its refusal
  assert.match(html, /a Safe made by one of Safe’s own factories \(version 1\.4\.1 or 1\.5\.0\)/)
  assert.equal(/1\.3\.0/.test(html + script.replace(/^ *(\/\/|\/?\*).*$/gm, '')), false)
})

test('the page asks no server for anything and keeps nothing', () => {
  // every script the page loads, by its own markup: its own one and the site's two for the pictures
  const sources = [...html.matchAll(/<script\b([^>]*)>/g)].map((m) => /\bsrc="([^"]+)"/.exec(m[1])?.[1])
  assert.deepEqual(sources, ['../design/visuals/kit.js', '../design/visuals/mountain.js', 'send.js'])
  for (const source of sources) {
    const text = readFileSync(new URL(source, import.meta.url), 'utf8')
    assert.ok(text.length > 100, source)
    for (const word of ['fetch(', 'XMLHttpRequest', 'WebSocket', 'EventSource', 'sendBeacon', 'localStorage', 'sessionStorage', 'indexedDB', 'document.cookie', 'import(', 'importScripts', 'eval(', 'innerHTML', 'window.open', 'new Image', 'Worker(', 'location.assign', 'location.replace', 'location.href'])
      assert.equal(text.includes(word), false, `${source}: ${word}`)
  }
  assert.equal(script, readFileSync(new URL('send.js', import.meta.url), 'utf8'))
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
