// Writes signer_requests.json: requests as docs/signer-protocol.md defines them, with digests from
// viem and the contract's ABI, independent of the phone's Rust. Public test values only.
//   node android/rust/fixtures/signer_requests.mjs
// APP_PACKAGE names another app/package.json whose node_modules has viem.
import { readFileSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
const here = path => fileURLToPath(new URL(path, import.meta.url))
const {
  concatHex, encodeAbiParameters, encodeFunctionData, encodePacked, getContractAddress, hashMessage,
  hashTypedData, keccak256, padHex, parseAbi, parseAbiParameters, size, stringToHex, toHex, zeroAddress, zeroHash,
} = createRequire(process.env.APP_PACKAGE ?? here('../../../app/package.json'))('viem')
const manifest = JSON.parse(readFileSync(here('../../../contracts/flat-owner.json')))
// The experimental type of payment keys, leanSPHINCS:160-v1, has a manifest of its own.
const L160 = JSON.parse(readFileSync(here('../../../contracts/flat-leansphincs-160.json'))).profile.id

const F = manifest.profiles.leanSphincsF.id, ORIGINAL = manifest.profiles.leanSphincsOriginal.id, D6 = manifest.profiles.d6.id
const ids = { 1: F, 2: ORIGINAL, 3: D6, 4: L160 }
const tag = s => keccak256(stringToHex(s))
const key = s => tag(`signer request test key ${s}`)
const abi = (types, values) => encodeAbiParameters(parseAbiParameters(types), values)
const NOW = 1_800_000_000n, DEADLINE = NOW + 3600n, SEPOLIA = 11155111, MAX = 24_576
const EMPTY = { digest: zeroHash, epoch: 0n, writes: 0n }
const DEVICE = 1n << 64n, TEAM = DEVICE + 2n, GUARDIAN = 2n << 64n, WORDS = 3n << 64n
// Each paying device has a block of rows: its own-Safe key first, a one-time tree's row, then its
// keys for shared Safes, up to the block's row 31.
const block = device => DEVICE + (BigInt(device) << 32n)

// --- the wallet: genesis key, member and its own Safe
const genesis = key('manager')
const owner = getContractAddress({
  opcode: 'CREATE2', from: manifest.deployer, salt: manifest.member.salt, bytecode: concatHex([manifest.member.initCodePrefix, genesis]),
})
const SAFE = { l2: '0x29fcB43b46531BcA003ddC8FCB67FFE91900C762', factory: '0x4e1DCf7AD4e460CfD30791CCC4F9c8a4f820ec67', handler: '0xfd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99' }
const setup = encodeFunctionData({
  abi: parseAbi(['function setup(address[],uint256,address,bytes,address,address,uint256,address)']),
  args: [[owner], 1n, zeroAddress, '0x', SAFE.handler, zeroAddress, 0n, zeroAddress],
})
const proxy = /PROXY_CREATION_CODE: Hex = '(0x[0-9a-f]+)'/.exec(readFileSync(here('../../../app/src/lib/solo.ts'), 'utf8'))[1]
const safe = getContractAddress({
  opcode: 'CREATE2', from: SAFE.factory, bytecode: concatHex([proxy, padHex(SAFE.l2, { size: 32 })]),
  salt: keccak256(encodePacked(['bytes32', 'uint256'], [keccak256(setup), BigInt(tag('winterlock.solo-safe.v1'))])),
})
const shared = '0x5afe5afe5afe5afe5afe5afe5afe5afe5afe5afe'

// --- the contract's statements
const domain = chain => keccak256(abi('bytes32,uint256,address,bytes32', [tag('Winterlock.flat.v1'), BigInt(chain), owner, plan]))
const statement = (chain, op, row, stamp, body) =>
  keccak256(abi('bytes32,uint8,uint128,bytes32,bytes32', [domain(chain), op, row, stamp, keccak256(body)]))
const plan = keccak256(abi('uint64,uint128,bytes32,bytes32', [1n, 0n, F, genesis]))
const fact = (role, profile) => keccak256(abi('bytes32,uint8,bytes32', [tag('Winterlock.fact.v1'), role, profile]))
const KEY = 'bytes32,bytes32,address,uint64,uint8,uint8'
const editBody = (row, h, k, deadline) => abi(`uint128,bytes32,uint64,uint64,${KEY},uint64`,
  [row, h.digest, h.epoch, h.writes, k.profile, k.material, k.scope, 0n, 0, k.rights, deadline])
const register = (chain, row, h, k, prior, authority, acceptance) => {
  const write = keccak256(abi(`bytes32,bytes32,uint64,uint64,uint128,${KEY}`,
    [tag('Winterlock.write.v1'), h.digest, h.epoch, h.writes, row, k.profile, k.material, k.scope, 0n, 0, k.rights]))
  const place = keccak256(abi('bytes32,uint128,bytes32,uint64,uint64', [domain(chain), row, write, h.epoch, h.writes + 1n]))
  return keccak256(abi('bytes32,bytes32,bytes32,bytes32,bytes32', [tag('Winterlock.registration.v1'), prior, place, authority, acceptance]))
}
// The words' own payment key, on `h` of its group: the grant by the manager whose stamp is given,
// then the key's possession.
const wordsKey = (chain, h, stamp, by, material) => {
  const body = editBody(WORDS, h, { profile: L160, material, scope: safe, rights: 8 }, DEADLINE)
  return [{ by, op: 1, digest: statement(chain, 1, 0n, stamp, body) }, { by: 'words', op: 2, digest: statement(chain, 2, 0n, stamp, body) }]
}
const rootStamp = chain => register(chain, 0n, EMPTY, { profile: F, material: genesis, scope: zeroAddress, rights: 3 }, zeroHash, fact(0, F), zeroHash)

// --- encoding
const u = (n, bytes) => toHex(n, { size: bytes })
const bytes = b => concatHex([u(size(b), 4), b])
const head = h => concatHex([h.digest, u(h.epoch, 8), u(h.writes, 8)])
const request = (kind, chain, ...parts) => concatHex([stringToHex('WLQ1'), u(kind, 1), u(chain, 8), genesis, ...parts])
const manage = (kind, parts, { chain = SEPOLIA, stamp = rootStamp(chain), profile = 1, signer = genesis, deadline = DEADLINE } = {}) =>
  request(kind, chain, plan, stamp, u(profile, 1), signer, ...parts, u(deadline, 8))
const vote = (kind, content, { chain = SEPOLIA, row = DEVICE, to = safe, stamp = key('stamp'), site = '' } = {}) =>
  request(kind, chain, plan, u(row, 16), stamp, to, u(size(stringToHex(site)), 2), stringToHex(site), bytes(content))

const accepted = [], refused = []
const refuse = (name, why, hex) => refused.push({ name, why, request: hex })

function grant(name, g, options = {}) {
  const chain = options.chain ?? SEPOLIA, stamp = rootStamp(chain)
  const phone = g.holder === 0
  const material = phone ? key('made by the phone') : g.material
  const effective = g.retire ? { digest: zeroHash, epoch: g.head.epoch + 1n, writes: 0n } : g.head
  const k = { profile: ids[g.profile ?? 1], material, scope: g.scope, rights: g.rights }
  const body = editBody(g.row, effective, k, DEADLINE)
  const statements = [{ by: 'signer', op: 1, digest: statement(chain, 1, 0n, stamp, body) }]
  if (phone) statements.push({ by: 'made', op: 2, digest: statement(chain, 2, 0n, stamp, body) })
  if (g.retire) statements.push({ by: 'signer', op: 3, digest: statement(chain, 3, 0n, stamp, abi('uint64,uint64,uint64', [g.row >> 64n, g.head.epoch, DEADLINE])) })
  // Allowing the key's type is what kind 02 signs, under the grant's deadline, and comes last.
  if (g.allow) statements.push({ by: 'signer', op: 0, digest: statement(chain, 0, 0n, stamp, abi('bytes32,bool,uint64', [k.profile, true, DEADLINE])) })
  const words = g.words && key('of the words')
  if (g.words) statements.push(...wordsKey(chain, g.words, stamp, 'signer', words))
  accepted.push({
    name, request: grantRequest(g, options), ...(phone && { made: material }), ...(words && { words }), statements,
    registration: register(chain, g.row, effective, k, stamp, fact(1, F), fact(2, k.profile)),
  })
}
const grantRequest = (g, options) => manage(1, [
  u(g.holder, 1), u(g.profile ?? 1, 1), u(g.row, 16), head(g.head), u(g.flags ?? (g.retire ? 1 : 0) + (g.allow ? 2 : 0) + (g.words ? 4 : 0), 1), g.material ?? zeroHash, g.scope, u(g.rights, 1),
  ...(g.words ? [head(g.words)] : []),
], options)
// Kind 09, for a device without the wallet's words: it makes the key and proves its possession.
// The manager grants the key elsewhere (kind 01, holder 3) with the same statement and deadline.
const enrolRequest = (g, options) => manage(9, [u(g.profile ?? 1, 1), u(g.row, 16), head(g.head), g.scope, u(g.rights, 1)], options)
function enrol(name, g, options = {}) {
  const chain = options.chain ?? SEPOLIA, stamp = rootStamp(chain), made = key('made by a device without the words')
  const k = { profile: ids[g.profile ?? 1], material: made, scope: g.scope, rights: g.rights }
  accepted.push({
    name, request: enrolRequest(g, options), made,
    statements: [{ by: 'made', op: 2, digest: statement(chain, 2, 0n, stamp, editBody(g.row, g.head, k, DEADLINE)) }],
    registration: register(chain, g.row, g.head, k, stamp, fact(1, F), fact(2, k.profile)),
  })
}
const own = { holder: 0, row: DEVICE, head: EMPTY, scope: safe, rights: 24 }
const used = { digest: key('head'), epoch: 3n, writes: 2n }
for (const chain of [11155111, 421614, 84532]) grant(`first payment key on ${chain}`, own, { chain })
grant('payment key held by the computer', { ...own, holder: 1, material: key('computer') })
grant('replacement that retires first', { ...own, head: used, retire: true })
grant('replacement after the retirement landed', { ...own, head: { digest: zeroHash, epoch: 4n, writes: 0n } })
grant('shared Safe', { ...own, row: TEAM, head: used, scope: shared, rights: 8 })
grant('guardian', { holder: 2, profile: 2, row: GUARDIAN, head: EMPTY, material: key('guardian'), scope: zeroAddress, rights: 32 })
// Type 4: the material is the hash of the key's 40 bytes, and the statements are the same otherwise.
grant('first payment key of type 4', { ...own, profile: 4 })
grant('payment key of type 4 held by the computer', { ...own, holder: 1, profile: 4, material: key('computer, type 4') })
grant('replacement of type 4 that retires first', { ...own, profile: 4, head: used, retire: true })
grant('shared Safe, type 4', { ...own, profile: 4, row: TEAM, head: used, scope: shared, rights: 8 })
// One request also allows the type, which a member doesn't do before its manager says so.
grant('first payment key of type 4, allowing the type', { ...own, profile: 4, allow: true })
grant('payment key of type 4 held by the computer, allowing the type', { ...own, holder: 1, profile: 4, material: key('computer, type 4'), allow: true })
grant('replacement of type 4 that retires first, allowing the type', { ...own, profile: 4, head: used, retire: true, allow: true })
grant('shared Safe, type 4, allowing the type', { ...own, profile: 4, row: TEAM, head: used, scope: shared, rights: 8, allow: true })
for (const chain of [11155111, 421614, 84532]) enrol(`payment key of a device without the words on ${chain}`, { ...own, profile: 4 }, { chain })
enrol('payment key of type 1 of a device without the words', own)
enrol('payment key of a device without the words, after a retirement', { ...own, profile: 4, head: { digest: zeroHash, epoch: 4n, writes: 0n } })
enrol('payment key of a device without the words for a shared Safe', { ...own, profile: 4, row: TEAM, head: used, scope: shared, rights: 8 })
const other = { ...own, holder: 3, profile: 4, material: key('made by a device without the words') }
grant('payment key held by another device, allowing the type', { ...other, allow: true })
grant('payment key held by another device that replaces the others', { ...other, head: used, retire: true })
grant('payment key held by another device for a shared Safe', { ...other, row: TEAM, head: used, scope: shared, rights: 8 })

// Further devices, each in a block of its own. Nothing is retired.
grant('payment key of a second device, this phone', { ...own, row: block(1), head: used, profile: 4 })
grant('payment key of a second device, the computer', { ...own, holder: 1, row: block(1), head: used, material: key('computer') })
grant('payment key of the last device', { ...other, row: block(15), head: used, allow: true })
grant("a second device's key for a shared Safe", { ...other, row: block(1) + 2n, head: used, scope: shared, rights: 8 })
grant("the last row for a shared Safe", { ...own, row: block(15) + 31n, head: used, scope: shared, rights: 8 })
enrol('payment key of a second device without the words', { ...own, profile: 4, row: block(1), head: used })

// Flag 4: the words' own payment key too, which nothing on the phone or the computer holds.
for (const chain of [11155111, 421614, 84532]) grant(`first payment key with the words' key on ${chain}`, { ...own, profile: 4, words: EMPTY }, { chain })
grant("first payment key of type 1 with the words' key", { ...own, words: EMPTY })
grant("payment key held by the computer, with the words' key", { ...own, holder: 1, material: key('computer'), words: EMPTY })
grant("payment key held by another device, with the words' key", { ...other, words: used })
grant("payment key of a second device with the words' key", { ...own, row: block(1), head: used, profile: 4, words: used })
// Holder 4: that key by itself.
const wordsOnly = { holder: 4, profile: 4, row: WORDS, head: EMPTY, scope: safe, rights: 8 }
function grantWords(name, g, options = {}) {
  const chain = options.chain ?? SEPOLIA, stamp = rootStamp(chain), words = key('of the words')
  const allow = { by: 'signer', op: 0, digest: statement(chain, 0, 0n, stamp, abi('bytes32,bool,uint64', [L160, true, DEADLINE])) }
  accepted.push({
    name, request: grantRequest(g, options), words, statements: [...wordsKey(chain, g.head, stamp, 'signer', words), ...(g.allow ? [allow] : [])],
  })
}
for (const chain of [11155111, 421614, 84532]) grantWords(`the words' key by itself on ${chain}`, wordsOnly, { chain })
grantWords("the words' key in place of an older one", { ...wordsOnly, head: used })
grantWords("the words' key, allowing its type", { ...wordsOnly, allow: true })

// Kind 0a removes keys of one device: an edit to an all-zero key at each row, in order, each on
// the head that the one before it leaves.
const NONE = { profile: zeroHash, material: zeroHash, scope: zeroAddress, rights: 0 }
const removeRequest = (h, keys, options) => manage(10, [head(h), u(options?.count ?? keys.length, 1), ...keys.flatMap(([row, material]) => [u(row, 16), material])], options)
function remove(name, h, keys, options = {}) {
  const chain = options.chain ?? SEPOLIA
  let at = h
  const statements = keys.map(([row]) => {
    const digest = statement(chain, 1, 0n, rootStamp(chain), editBody(row, at, NONE, DEADLINE))
    at = { ...at, writes: at.writes + 1n, digest: keccak256(abi(`bytes32,bytes32,uint64,uint64,uint128,${KEY}`,
      [tag('Winterlock.write.v1'), at.digest, at.epoch, at.writes, row, NONE.profile, NONE.material, NONE.scope, 0n, 0, NONE.rights])) }
    return { by: 'signer', op: 1, digest }
  })
  accepted.push({ name, request: removeRequest(h, keys, options), statements })
}
const four = { ...used, writes: 7n }
for (const chain of [11155111, 421614, 84532]) remove(`remove a second device on ${chain}`, used, [[block(1), key('second device')]], { chain })
remove('remove the first device', used, [[DEVICE, key('computer')]])
remove("remove a device's four keys", four, [[block(2), key('a')], [block(2) + 1n, key('tree')], [block(2) + 2n, key('b')], [block(2) + 31n, key('c')]])
remove("remove a device's keys for shared Safes", used, [[TEAM, key('a')], [TEAM + 5n, key('b')]])

const simple = (name, kind, parts, op, row, body, options = {}) => accepted.push({
  name, request: manage(kind, parts, options),
  statements: [{ by: 'signer', op, digest: statement(SEPOLIA, op, row, options.stamp ?? rootStamp(SEPOLIA), body) }],
})
for (const [profile, enable] of [[3, true], [2, true], [2, false], [4, true], [4, false]])
  simple(`${enable ? 'enable' : 'disable'} key type ${profile}`, 2, [u(profile, 1), u(enable ? 1 : 0, 1)], 0, 0n, abi('bytes32,bool,uint64', [ids[profile], enable, DEADLINE]))
// Kind 03: the words' own payment key changes with them. The next manager signs that grant, under
// the stamp that the change gives it.
const rotateRequest = (h, words, options, scope = safe) => manage(3, [head(h), u(1, 1), head(words), scope], options)
function rotate(name, h, words, options = {}) {
  const chain = options.chain ?? SEPOLIA, stamp = rootStamp(chain), made = key('next manager'), next = key('of the next words')
  const k = { profile: F, material: made, scope: zeroAddress, rights: 3 }
  const body = editBody(0n, h, k, DEADLINE)
  accepted.push({
    name, request: rotateRequest(h, words, options), made, words: next,
    statements: [
      { by: 'signer', op: 1, digest: statement(chain, 1, 0n, stamp, body) }, { by: 'made', op: 2, digest: statement(chain, 2, 0n, stamp, body) },
      ...wordsKey(chain, words, register(chain, 0n, h, k, stamp, fact(1, F), fact(2, F)), 'made', next),
    ],
  })
}
const genesisHead = { digest: key('head of group 0'), epoch: 0n, writes: 1n }
for (const chain of [11155111, 421614, 84532]) rotate(`change of words on ${chain}`, genesisHead, used, { chain })
rotate("change of words where the old ones have no payment key", used, EMPTY)
simple('retire the payment keys', 4, [u(1n, 8), u(3n, 8)], 3, 0n, abi('uint64,uint64,uint64', [1n, 3n, DEADLINE]))
simple('guardian possession', 5, [head(EMPTY), u(2, 1), key('guardian')], 2, 0n,
  editBody(GUARDIAN, EMPTY, { profile: ORIGINAL, material: key('guardian'), scope: zeroAddress, rights: 32 }, DEADLINE))
const next = [head(used), u(2n, 8), u(1, 1), key('successor')]
const reset = abi('bytes32,uint64,uint64,uint64,uint128,bytes32,bytes32,uint64', [used.digest, used.epoch, used.writes, 2n, 0n, F, key('successor'), DEADLINE])
simple('release', 6, next, 4, GUARDIAN, reset, { stamp: key('guardian stamp'), profile: 2, signer: key('guardian') })
simple('accept', 7, next, 5, GUARDIAN, reset, { stamp: key('guardian stamp'), signer: key('successor') })

// --- votes
const SAFE_TX = [['to', 'address'], ['value', 'uint256'], ['data', 'bytes'], ['operation', 'uint8'], ['safeTxGas', 'uint256'], ['baseGas', 'uint256'],
  ['gasPrice', 'uint256'], ['gasToken', 'address'], ['refundReceiver', 'address'], ['nonce', 'uint256']].map(([name, type]) => ({ name, type }))
const PLAIN = { to: '0x1111111111111111111111111111111111111111', value: 0n, data: '0x', operation: 0, safeTxGas: 0n, baseGas: 0n, gasPrice: 0n, gasToken: zeroAddress, refundReceiver: zeroAddress, nonce: 7n }
const packed = t => concatHex([t.to, u(t.value, 32), u(t.operation, 1), u(t.safeTxGas, 32), u(t.baseGas, 32), u(t.gasPrice, 32), t.gasToken, t.refundReceiver, u(t.nonce, 32), t.data])
const at = (chain, account) => ({ chainId: chain, verifyingContract: account })
function voted(name, kind, content, digest, message, nonce, options = {}) {
  const { chain = SEPOLIA, row = DEVICE, to = safe, stamp = key('stamp') } = options
  const body = abi('uint128,address,bytes32,bool,uint256,uint8', [row, to, digest, message, nonce, 0])
  accepted.push({ name, request: vote(kind, content, options), vote: statement(chain, 6, row, stamp, body) })
}
function pay(name, fields, options = {}) {
  const t = { ...PLAIN, ...fields }
  const digest = hashTypedData({ domain: at(options.chain ?? SEPOLIA, options.to ?? safe), types: { SafeTx: SAFE_TX }, primaryType: 'SafeTx', message: t })
  voted(name, 0x10, packed(t), digest, false, t.nonce, options)
}
const say = (name, kind, content, hash, options = {}) => voted(name, kind, content, hashTypedData({
  domain: at(options.chain ?? SEPOLIA, safe), types: { SafeMessage: [{ name: 'message', type: 'bytes' }] }, primaryType: 'SafeMessage', message: { message: hash },
}), true, 0n, options)
const USDC = '0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238', friend = '0x2222222222222222222222222222222222222222'
const transfer = (to, amount) => encodeFunctionData({ abi: parseAbi(['function transfer(address,uint256)']), args: [to, amount] })
const FEE = { safeTxGas: 60_000n, baseGas: 150_000n, gasPrice: 1n, refundReceiver: friend }
pay('ETH payment', { value: 10n ** 16n })
pay('ETH payment with a network fee', { value: 1n, ...FEE })
pay('token payment', { to: USDC, data: transfer(friend, 2_500_000n) })
pay('contract call', { value: 5n, data: '0xdeadbeef00' }, { site: 'app.example.org' })
pay('cancellation', { to: safe })
pay('approval in a shared Safe', { value: 1n }, { row: TEAM + 4n, to: shared, chain: 84532 })
pay('ETH payment by a second device', { value: 1n }, { row: block(1) })
pay("a second device's approval in a shared Safe", { value: 1n }, { row: block(1) + 2n, to: shared })
for (const [name, text] of [['text', 'Sign in to example.org\nNonce: 4217'], ['non-ASCII text', 'Gr\u00fc\u00dfe \u{1f44b}']])
  say(`personal message, ${name}`, 0x11, stringToHex(text), hashMessage(text), { site: 'example.org' })
say('personal message, bytes', 0x11, '0x00ff10', hashMessage({ raw: '0x00ff10' }))
say('personal message by a second device', 0x11, stringToHex('hi'), hashMessage('hi'), { row: block(1) })

const DOMAIN = [{ name: 'name', type: 'string' }, { name: 'chainId', type: 'uint256' }, { name: 'verifyingContract', type: 'address' }]
const permit = {
  types: {
    EIP712Domain: DOMAIN,
    Order: [{ name: 'maker', type: 'Person' }, { name: 'others', type: 'Person[]' }, { name: 'pair', type: 'uint8[2]' }, { name: 'delta', type: 'int64' },
      { name: 'limit', type: 'uint256' }, { name: 'open', type: 'bool' }, { name: 'id', type: 'bytes4' }, { name: 'extra', type: 'bytes' }, { name: 'none', type: 'string[]' }],
    Person: [{ name: 'name', type: 'string' }, { name: 'wallet', type: 'address' }],
  },
  primaryType: 'Order',
  domain: { name: 'Example', chainId: SEPOLIA, verifyingContract: friend },
  message: {
    maker: { name: 'Ada', wallet: friend }, others: [{ name: 'Bob', wallet: PLAIN.to }, { name: '\u00c7em \u202e', wallet: friend }], pair: [1, 255], delta: '-9223372036854775808',
    limit: '115792089237316195423570985008687907853269984665640564039457584007913129639935', open: true, id: '0x01020304', extra: '0xabcdef', none: [],
  },
}
const json = td => stringToHex(JSON.stringify(td))
const typedHash = td => hashTypedData({ ...td, message: { ...td.message } })
say('typed data', 0x12, json(permit), typedHash(permit), { site: 'example.org' })
const { EIP712Domain: _, ...bare } = permit.types
if (typedHash(permit) !== typedHash({ ...permit, types: bare })) throw new Error('viem infers another domain')

// Exactly at each limit, and one over it. docs/signer-protocol.md, Rules for messages, says how to count.
const only = (fields, message) => ({ types: { EIP712Domain: DOMAIN, Limit: fields }, primaryType: 'Limit', domain: permit.domain, message })
const utf8 = s => size(stringToHex(s))
// \u202e is 3 bytes, 1 UTF-16 unit and 8 characters when escaped, so only the documented count passes.
const pretty = over => {
  const td = pad => only([{ name: 'text', type: 'string' }], { text: '\u202e' + 'a'.repeat(pad) })
  return td(8_000 + over - JSON.stringify(td(0).message, null, 2).length)
}
const shown = over => {
  const list = 'l'.repeat(120), items = Array(120).fill(1)
  const used = items.reduce((n, _, i) => n + utf8(`${list}[${i}]`) + utf8('uint8') + 1, utf8('text') + utf8('string'))
  const text = '\u202e', left = 16_000 + over - used - utf8(text)
  return only([{ name: list, type: 'uint8[]' }, { name: 'text', type: 'string' }], { [list]: items, text: text + 'a'.repeat(left) })
}
const nested = n => only([{ name: 'deep', type: 'uint8' + '[]'.repeat(n) }], { deep: Array(n).fill(0).reduce(v => [v], 1) })
const SITE = 'a'.repeat(198) + '\u00e9' // 199 characters, 200 bytes
for (const [name, td, options] of [['8,000 characters', pretty(0)], ['16,000 bytes shown', shown(0)], ['32 levels', nested(32)], ['a 200-byte site name', permit, { site: SITE }]])
  say(`typed data, ${name}`, 0x12, json(td), typedHash(td), options)

// --- refused, with words the phone's reason contains
refuse('empty', 'complete', '0x')
refuse('other format', 'newer app', concatHex([stringToHex('WLQ2'), '0x01']))
refuse('unknown kind', 'newer app', request(0x20, SEPOLIA))
refuse('one-time tree is reserved', 'newer app', request(0x08, SEPOLIA))
refuse('mainnet', 'network', grantRequest(own, { chain: 1, stamp: key('stamp') }))
refuse('trailing byte', 'complete', concatHex([grantRequest(own), '0x00']))
refuse('cut short', 'complete', grantRequest(own).slice(0, -2))
refuse('too large', 'too large', concatHex([grantRequest(own), '0x' + '00'.repeat(MAX)]))
refuse('expired', 'expired', grantRequest(own, { deadline: NOW }))
refuse('deadline too far ahead', 'too far', grantRequest(own, { deadline: NOW + 4201n }))
refuse("another Safe as the wallet's own", 'own Safe', grantRequest({ ...own, scope: shared }))
refuse('own Safe at a shared row', 'own Safe', grantRequest({ ...own, row: TEAM, rights: 8 }))
refuse('row of the one-time tree', 'place', grantRequest({ ...own, row: DEVICE + 1n, scope: shared, rights: 8 }))
refuse('manager rights for a payment key', 'rights', grantRequest({ ...own, rights: 3 }))
refuse('message rights for a shared Safe', 'rights', grantRequest({ ...own, row: TEAM, scope: shared, rights: 24 }))
refuse('retirement for a shared Safe', 'replace', grantRequest({ ...own, row: TEAM, scope: shared, rights: 8, head: used, retire: true }))
refuse('guardian with manager rights', 'guardian', grantRequest({ holder: 2, profile: 2, row: GUARDIAN, head: EMPTY, material: key('guardian'), scope: zeroAddress, rights: 33 }))
refuse('disable the manager key type', 'lock', manage(2, [u(1, 1), u(0, 1)]))
refuse('retire the manager', 'retired', manage(4, [u(0n, 8), u(0n, 8)]))
refuse('accept by another key', 'successor', manage(7, next, { stamp: key('guardian stamp') }))
refuse("allowing the manager's own key type", 'always allowed', grantRequest({ ...own, allow: true }))
refuse("allowing the manager's own key type for the computer's key", 'always allowed', grantRequest({ ...own, holder: 1, material: key('computer'), head: used, retire: true, allow: true }))
refuse('allowing a key type for a guardian', 'guardian', grantRequest({ holder: 2, profile: 2, row: GUARDIAN, head: EMPTY, material: key('guardian'), scope: zeroAddress, rights: 32, allow: true }))
refuse('unknown flag in a grant', 'complete', grantRequest({ ...own, profile: 4, flags: 8 }))
refuse("the words' key without its head", 'complete', grantRequest({ ...own, profile: 4, flags: 4 }))
// The head's first bytes are then read as the deadline.
refuse("a head of the words' key without its flag", 'expired', grantRequest({ ...own, profile: 4, words: EMPTY, flags: 0 }))
// Together with another proof, the reply would be longer than a message may be.
refuse("the words' key with a retirement", 'complete', grantRequest({ ...own, profile: 4, head: used, words: EMPTY, retire: true }))
refuse("the words' key with a key type to allow", 'complete', grantRequest({ ...own, profile: 4, words: EMPTY, allow: true }))
refuse("the words' key with a key for a shared Safe", 'comes only with', grantRequest({ ...own, profile: 4, row: TEAM, head: used, scope: shared, rights: 8, words: EMPTY }))
refuse("the words' key with a guardian", 'guardian', grantRequest({ holder: 2, profile: 2, row: GUARDIAN, head: EMPTY, material: key('guardian'), scope: zeroAddress, rights: 32, words: EMPTY }))
refuse("the words' key, named by the computer", 'who should hold it', grantRequest({ ...wordsOnly, material: key('computer') }))
refuse("the words' key at a device's row", "recovery words' payment key", grantRequest({ ...wordsOnly, row: DEVICE }))
refuse("the words' key of type 1", "recovery words' payment key", grantRequest({ ...wordsOnly, profile: 1 }))
refuse("the words' key with message rights", "recovery words' payment key", grantRequest({ ...wordsOnly, rights: 24 }))
refuse("the words' key that retires a group", "recovery words' payment key", grantRequest({ ...wordsOnly, head: used, retire: true }))
refuse("the words' key twice", "recovery words' payment key", grantRequest({ ...wordsOnly, words: EMPTY }))
refuse("the words' key for a shared Safe", 'own Safe', grantRequest({ ...wordsOnly, scope: shared }))
refuse("a device's key at the row of the words' key", 'place', grantRequest({ ...own, profile: 4, row: WORDS, rights: 8 }))
refuse("removal of the words' key", 'Only payment keys', manage(10, [head(used), u(1, 1), u(WORDS, 16), key('of the words')]))
refuse("change of words that leaves out the words' key", 'complete', manage(3, [head(used), u(1, 1)]))
refuse('change of words for another Safe', 'own Safe', rotateRequest(used, EMPTY, {}, shared))
refuse("another device's key that isn't named", 'who should hold it', grantRequest({ ...own, holder: 3, profile: 4, material: zeroHash }))
refuse("another device's key that is the manager's", 'who should hold it', grantRequest({ ...own, holder: 3, profile: 4, material: genesis }))
// The rows between the blocks belong to nobody.
for (const [name, row] of [['row after the last one for a shared Safe', DEVICE + 32n], ['row between two devices', block(1) - 1n],
  ['row of a 17th device', block(16)], ["second device's one-time tree", block(1) + 1n]])
  refuse(name, 'place', grantRequest({ ...own, row, scope: shared, rights: 8 }))
refuse("own Safe at a second device's shared row", 'own Safe', grantRequest({ ...own, row: block(1) + 2n, rights: 8 }))
refuse('shared Safe at the first row of a second device', 'own Safe', grantRequest({ ...own, row: block(1), scope: shared, rights: 8 }))
refuse('second device with the rights for a shared Safe', 'rights', grantRequest({ ...own, row: block(1), rights: 8 }))
refuse('second device that retires the others', 'replace', grantRequest({ ...own, row: block(1), head: used, retire: true }))
refuse('17th device without the words', 'place', enrolRequest({ ...own, profile: 4, row: block(16) }))
const a = [DEVICE, key('a')], b = [TEAM, key('b')]
refuse('removal of nothing', 'complete', removeRequest(used, []))
refuse('removal of five keys', 'complete', removeRequest({ ...used, writes: 9n }, [0n, 2n, 3n, 4n, 5n].map(n => [DEVICE + n, key(`key ${n}`)])))
refuse('removal of more keys than were written', 'complete', removeRequest({ ...used, writes: 1n }, [a, b]))
refuse('removal on an empty head', 'complete', removeRequest(EMPTY, [a]))
refuse('removal with one key too few', 'complete', removeRequest(used, [a], { count: 2 }))
refuse('removal of an unnamed key', 'complete', removeRequest(used, [[DEVICE, zeroHash]]))
refuse('removal out of order', 'order', removeRequest(used, [b, a]))
refuse('removal of one row twice', 'order', removeRequest(used, [a, a]))
refuse('removal of two devices', 'one device', removeRequest(used, [a, [block(1), key('b')]]))
refuse('removal of the manager', 'Only payment keys', removeRequest(used, [[0n, key('a')]]))
refuse('removal of the guardian', 'Only payment keys', removeRequest(used, [[GUARDIAN, key('guardian')]]))
refuse('removal of a row between two devices', 'Only payment keys', removeRequest(used, [[DEVICE + 32n, key('a')]]))
refuse("removal that names the manager's key", 'payment key', removeRequest(used, [[DEVICE, genesis]]))
refuse('expired removal', 'expired', removeRequest(used, [a], { deadline: NOW }))
refuse('unknown holder', 'complete', grantRequest({ ...own, holder: 5, profile: 4, material: key('computer') }))
refuse('one-time key of a device without the words', 'key type', enrolRequest({ ...own, profile: 3 }))
refuse('guardian row on a device without the words', 'place', enrolRequest({ ...own, profile: 4, row: GUARDIAN, scope: shared, rights: 32 }))
refuse('manager rights on a device without the words', 'rights', enrolRequest({ ...own, profile: 4, rights: 3 }))
refuse('message rights for a shared Safe on a device without the words', 'rights', enrolRequest({ ...own, profile: 4, row: TEAM, scope: shared, rights: 24 }))
refuse("another Safe as the wallet's own on a device without the words", 'own Safe', enrolRequest({ ...own, profile: 4, scope: shared }))
refuse('expired, on a device without the words', 'expired', enrolRequest({ ...own, profile: 4 }, { deadline: NOW }))
// Type 4 is for payment keys, and a payment key has type 1 or 4.
const successor4 = [head(used), u(2n, 8), u(4, 1), key('successor')]
refuse('manager of type 4', 'only for payment keys', manage(4, [u(1n, 8), u(3n, 8)], { profile: 4 }))
refuse('new words of type 4', 'only for payment keys', manage(3, [head(used), u(4, 1), head(EMPTY), safe]))
refuse('guardian of type 4', 'only for payment keys', grantRequest({ holder: 2, profile: 4, row: GUARDIAN, head: EMPTY, material: key('guardian'), scope: zeroAddress, rights: 32 }))
refuse('guardian possession of type 4', 'only for payment keys', manage(5, [head(EMPTY), u(4, 1), key('guardian')]))
refuse('release to a successor of type 4', 'only for payment keys', manage(6, successor4, { stamp: key('guardian stamp'), profile: 2, signer: key('guardian') }))
refuse('accept by a successor of type 4', 'only for payment keys', manage(7, successor4, { stamp: key('guardian stamp'), profile: 4, signer: key('successor') }))
refuse('payment key of type 2', "can't have that key type", grantRequest({ ...own, profile: 2 }))
refuse('one-time payment key', "can't have that key type", grantRequest({ ...own, profile: 3 }))
const badPay = (name, why, fields, options) => refuse(name, why, vote(0x10, packed({ ...PLAIN, ...fields }), options))
badPay('zero-value call with no data', 'no amount', {})
badPay('delegatecall', 'code', { operation: 1, value: 1n })
badPay('enable a module', 'controls', { to: safe, data: '0x610b5925' })
badPay('owner change', 'controls', { to: safe, data: '0x0d582f13' })
badPay('call to the owner', 'paid or called', { to: owner, value: 1n })
badPay('token amount of 0', 'no amount', { to: USDC, data: transfer(friend, 0n) })
badPay('tokens to the token', 'receive', { to: USDC, data: transfer(USDC, 1n) })
badPay('short token transfer', 'malformed', { to: USDC, data: '0xa9059cbb00' })
badPay('fee without a receiver', 'fee', { value: 1n, ...FEE, refundReceiver: zeroAddress })
badPay('shared Safe, fee in a token', 'fee', { value: 1n, ...FEE, gasToken: USDC }, { row: TEAM, to: shared })
badPay('shared Safe, another gas price', 'fee', { value: 1n, ...FEE, gasPrice: 2n }, { row: TEAM, to: shared })
badPay('shared Safe, fee without a receiver', 'fee', { value: 1n, ...FEE, refundReceiver: zeroAddress }, { row: TEAM, to: shared })
refuse('message for a shared Safe', 'shared', vote(0x11, stringToHex('hi'), { row: TEAM, to: shared }))
refuse("message at a second device's shared row", 'shared', vote(0x11, stringToHex('hi'), { row: block(1) + 2n, to: shared }))
badPay('payment at a row between two devices', 'place', { value: 1n }, { row: DEVICE + 32n, to: shared })
badPay("payment at the row of the words' key", 'place', { value: 1n }, { row: WORDS })
badPay("payment at a second device's one-time row", 'place', { value: 1n }, { row: block(1) + 1n })
for (const [name, n] of [['empty', 0], ['32-byte', 32], ['long', 2001]]) refuse(`${name} personal message`, 'message', vote(0x11, '0x' + '61'.repeat(n)))
const badTyped = (name, why, td) => refuse(name, why, vote(0x12, json(td)))
badTyped('typed data without EIP712Domain', "isn't valid", { ...permit, types: bare })
badTyped('typed data for another network', 'different network', { ...permit, domain: { ...permit.domain, chainId: 1 } })
badTyped('typed data without a chain', 'which network', { ...permit, types: { ...permit.types, EIP712Domain: [DOMAIN[0], DOMAIN[2]] }, domain: { name: 'Example', verifyingContract: friend } })
badTyped('unsigned domain value', 'which network', { ...permit, domain: { ...permit.domain, version: '1' } })
badTyped("typed data for the wallet's Safe", 'own accounts', { ...permit, domain: { ...permit.domain, verifyingContract: safe } })
badTyped('typed data for the owner', 'own accounts', { ...permit, domain: { ...permit.domain, verifyingContract: owner } })
badTyped('missing field', "isn't valid", { ...permit, message: { ...permit.message, open: undefined } })
badTyped('integer too wide', "isn't valid", { ...permit, message: { ...permit.message, pair: [1, 256] } })
badTyped('integer with a leading zero', "isn't valid", { ...permit, message: { ...permit.message, limit: '01' } })
badTyped('very long typed data', 'too long', { ...permit, message: { ...permit.message, extra: '0x' + 'ab'.repeat(4000) } })
badTyped('typed data, 8,001 characters', 'too long', pretty(1))
badTyped('typed data, 16,001 bytes shown', 'too long', shown(1))
badTyped('typed data, 33 levels', "isn't valid", nested(33))
refuse('a 201-byte site name', 'site', vote(0x12, json(permit), { site: SITE + 'a' }))
for (const primaryType of ['SafeTx', 'SafeMessage', 'SafeOp', 'EIP712Domain'])
  badTyped(`typed data of type ${primaryType}`, 'approval', { ...permit, primaryType, types: { ...permit.types, [primaryType]: permit.types[primaryType] ?? permit.types.Order } })

writeFileSync(here('signer_requests.json'), JSON.stringify({
  note: 'Written by signer_requests.mjs. Public test values only.', maxBytes: MAX, now: Number(NOW), genesis, owner, safe, accepted, refused,
}, null, 1) + '\n')
console.log(`${accepted.length} accepted, ${refused.length} refused`)
