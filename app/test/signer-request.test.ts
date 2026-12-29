// Against the vectors both sides share (android/rust/fixtures/signer_requests.json): the encoder
// gives each accepted request byte for byte, with the digests viem gave the vectors, and refuses
// what the phone refuses.
import { readFileSync } from 'node:fs'
import { type Address, type Hex, concatBytes, hashTypedData, hexToBytes, keccak256, stringToBytes, toHex, zeroAddress, zeroHash } from 'viem'
import { describe, expect, it } from 'vitest'
import fixture from '../../android/rust/fixtures/signer_requests.json'
import { type ManagementAsk, type SignerAsk, type VoteAsk, checkReply, phoneTypedData, readReply, readSetupCode, signerRequest, signerStatements } from '../src/lib/signer-request'
import { directCore, wasm } from './flat-helpers'
import { paymentKey, paymentKey160, phoneReply, readRequest, testKey } from './signer-phone'

const now = BigInt(fixture.now)
const genesis = fixture.genesis as Hex
const KEY = keccak256('0x01')
const core = directCore()
type Vector = { name: string; request: Hex; made?: Hex; words?: Hex; vote?: Hex; statements?: { by: string; op: number; digest: Hex }[]; why: string }
const accepted = fixture.accepted as unknown as Vector[]
const refused = fixture.refused as unknown as Vector[]
const named = (name: string) => readRequest(accepted.find(v => v.name === name)!.request, KEY)

describe('the shared vectors', () => {
  // The wallet's own limit counts the whole typed request, types and domain included, so it refuses
  // this one before the phone's limit, which counts the message.
  const WALLET = 'typed data, 8,000 characters'

  it.each(accepted.filter(v => v.name !== WALLET).map(v => [v.name, v] as const))('%s', async (_, v) => {
    const request = signerRequest(readRequest(v.request, KEY), now)
    expect(request.bytes).toBe(v.request.toLowerCase())
    expect(request.hash).toBe(keccak256(v.request))
    expect(await signerStatements(core, request, v.made, v.words)).toEqual(v.statements?.map(({ op, digest }) => ({ op, digest })) ?? [{ op: 6, digest: v.vote }])
  })

  // Bytes no request's fields give, so only a reader of them meets these.
  const READER = ['empty', 'other format', 'unknown kind', 'one-time tree is reserved', 'trailing byte', 'cut short', 'too large', 'unknown flag in a grant', 'unknown holder', 'removal with one key too few',
    'the words\' key without its head', 'a head of the words\' key without its flag', 'the words\' key with a retirement', 'the words\' key with a key type to allow',
    'change of words that leaves out the words\' key']
  // The encoder repairs these two: it writes the domain's type out, and a number without its zero.
  const MENDED = ['typed data without EIP712Domain', 'integer with a leading zero']

  it('refuses the others, each for the phone’s reason', () => {
    const why = (v: Vector) => {
      const ask = readRequest(v.request, KEY)
      try {
        signerRequest(ask, now)
      } catch (e) {
        return (e as Error).message
      }
      throw new Error(`accepted: ${v.name}`)
    }
    expect(Object.fromEntries(refused.filter(v => ![...READER, ...MENDED].includes(v.name)).map(v => [v.name, why(v)]))).toMatchInlineSnapshot(`
      {
        "17th device without the words": "That place in the signer isn’t for a payment key.",
        "32-byte personal message": "Use a nonempty message of up to 2000 bytes. The local wallet refuses 32-byte hashes.",
        "a 201-byte site name": "This site’s name is too long for the phone.",
        "a device's key at the row of the words' key": "That place in the signer isn’t for a payment key.",
        "accept by a successor of type 4": "This key type is only for payment keys.",
        "accept by another key": "Only the successor can accept.",
        "allowing a key type for a guardian": "A guardian can only get the right to recover.",
        "allowing the manager's own key type": "The wallet’s own key type is always allowed.",
        "allowing the manager's own key type for the computer's key": "The wallet’s own key type is always allowed.",
        "another Safe as the wallet's own": "That address isn’t this wallet’s own Safe.",
        "another Safe as the wallet's own on a device without the words": "That address isn’t this wallet’s own Safe.",
        "another device's key that is the manager's": "The key in this request doesn’t match who should hold it.",
        "another device's key that isn't named": "The key in this request doesn’t match who should hold it.",
        "call to the owner": "Only a direct local ETH payment with optional relayer terms is supported.",
        "change of words for another Safe": "That address isn’t this wallet’s own Safe.",
        "deadline too far ahead": "The deadline is too far ahead. Check this computer’s clock.",
        "delegatecall": "The phone signs only plain calls, not a delegatecall or a batch.",
        "disable the manager key type": "Turning off the manager’s own key type would lock the wallet.",
        "empty personal message": "Use a nonempty message of up to 2000 bytes. The local wallet refuses 32-byte hashes.",
        "enable a module": "The phone doesn’t sign this. It calls the Safe itself (function 0x610b5925). A call to the Safe itself can enable a module, set a guard or a fallback handler, or add a signer.",
        "expired": "This request has expired. Start again, or check this computer’s clock.",
        "expired removal": "This request has expired. Start again, or check this computer’s clock.",
        "expired, on a device without the words": "This request has expired. Start again, or check this computer’s clock.",
        "fee without a receiver": "This fee names no receiver, so the Safe would pay whoever submits the transaction. The phone doesn’t sign it.",
        "guardian of type 4": "This key type is only for payment keys.",
        "guardian possession of type 4": "This key type is only for payment keys.",
        "guardian row on a device without the words": "That place in the signer isn’t for a payment key.",
        "guardian with manager rights": "A guardian can only get the right to recover.",
        "integer too wide": "the typed data doesn’t hash as EIP-712 says: Number "256" is not in safe 8-bit unsigned integer range (0 to 255)",
        "long personal message": "Use a nonempty message of up to 2000 bytes. The local wallet refuses 32-byte hashes.",
        "mainnet": "The phone doesn’t sign for this network.",
        "manager of type 4": "This key type is only for payment keys.",
        "manager rights for a payment key": "These rights don’t fit a payment key.",
        "manager rights on a device without the words": "These rights don’t fit a payment key.",
        "message at a second device's shared row": "A shared Safe’s payment key doesn’t sign messages.",
        "message for a shared Safe": "A shared Safe’s payment key doesn’t sign messages.",
        "message rights for a shared Safe": "These rights don’t fit a payment key.",
        "message rights for a shared Safe on a device without the words": "These rights don’t fit a payment key.",
        "missing field": "the typed data doesn’t hash as EIP-712 says: Invalid boolean value: "undefined" (type: undefined). Expected: \`true\` or \`false\`.",
        "new words of type 4": "This key type is only for payment keys.",
        "one-time key of a device without the words": "A payment key can’t have this key type.",
        "one-time payment key": "A payment key can’t have this key type.",
        "own Safe at a second device's shared row": "This wallet’s own Safe has a different payment key.",
        "own Safe at a shared row": "This wallet’s own Safe has a different payment key.",
        "owner change": "The phone doesn’t sign this. It calls the Safe itself (function 0x0d582f13). A call to the Safe itself can enable a module, set a guard or a fallback handler, or add a signer.",
        "payment at a row between two devices": "That place in the signer isn’t for a payment key.",
        "payment at a second device's one-time row": "That place in the signer isn’t for a payment key.",
        "payment at the row of the words' key": "That place in the signer isn’t for a payment key.",
        "payment key of type 2": "A payment key can’t have this key type.",
        "release to a successor of type 4": "This key type is only for payment keys.",
        "removal of a row between two devices": "Only payment keys can be removed.",
        "removal of an unnamed key": "A key or registration in the phone’s request is missing.",
        "removal of five keys": "One request removes 1 to 4 keys.",
        "removal of more keys than were written": "The signer’s history in the phone’s request is inconsistent.",
        "removal of nothing": "One request removes 1 to 4 keys.",
        "removal of one row twice": "One request removes the keys of one device, in the order of their places.",
        "removal of the guardian": "Only payment keys can be removed.",
        "removal of the manager": "Only payment keys can be removed.",
        "removal of the words' key": "Only payment keys can be removed.",
        "removal of two devices": "One request removes the keys of one device, in the order of their places.",
        "removal on an empty head": "The signer’s history in the phone’s request is inconsistent.",
        "removal out of order": "One request removes the keys of one device, in the order of their places.",
        "removal that names the manager's key": "The key in this request isn’t a payment key.",
        "retire the manager": "Only payment keys or a guardian can be retired.",
        "retirement for a shared Safe": "Only a new key for this wallet’s own Safe can replace the old ones.",
        "row after the last one for a shared Safe": "That place in the signer isn’t for a payment key.",
        "row between two devices": "That place in the signer isn’t for a payment key.",
        "row of a 17th device": "That place in the signer isn’t for a payment key.",
        "row of the one-time tree": "That place in the signer isn’t for a payment key.",
        "second device that retires the others": "Only a new key for this wallet’s own Safe can replace the old ones.",
        "second device with the rights for a shared Safe": "These rights don’t fit a payment key.",
        "second device's one-time tree": "That place in the signer isn’t for a payment key.",
        "shared Safe at the first row of a second device": "That address isn’t this wallet’s own Safe.",
        "shared Safe, another gas price": "The phone signs only a network fee in ETH with a gas price of 1.",
        "shared Safe, fee in a token": "The phone signs only a network fee in ETH with a gas price of 1.",
        "shared Safe, fee without a receiver": "This fee names no receiver, so the Safe would pay whoever submits the transaction. The phone doesn’t sign it.",
        "short token transfer": "This token transfer is malformed.",
        "the words' key at a device's row": "The recovery words’ payment key can only pay from this wallet’s own Safe.",
        "the words' key for a shared Safe": "That address isn’t this wallet’s own Safe.",
        "the words' key of type 1": "The recovery words’ payment key can only pay from this wallet’s own Safe.",
        "the words' key that retires a group": "The recovery words’ payment key can only pay from this wallet’s own Safe.",
        "the words' key twice": "The recovery words’ payment key can only pay from this wallet’s own Safe.",
        "the words' key with a guardian": "A guardian can only get the right to recover.",
        "the words' key with a key for a shared Safe": "The recovery words’ payment key comes only with a key for this wallet’s own Safe, and nothing else.",
        "the words' key with message rights": "The recovery words’ payment key can only pay from this wallet’s own Safe.",
        "the words' key, named by the computer": "The key in this request doesn’t match who should hold it.",
        "token amount of 0": "This token transfer has no amount, or has ETH attached.",
        "tokens to the token": "Choose a recipient other than the zero address, this Safe, its owner or the token.",
        "typed data for another network": "the typed data is for chain 1, not 11155111: refused",
        "typed data for the owner": "The user rejected the request.",
        "typed data for the wallet's Safe": "The typed data names the connected account as its verifyingContract. Winterlock doesn’t sign such data for a site.",
        "typed data of type EIP712Domain": "The signed domain must include the local chainId as uint256.",
        "typed data of type SafeMessage": "It is a Safe’s own kind of message (SafeMessage). If your wallet is a signer of another Safe, this signature could count as that Safe’s signature of a message.",
        "typed data of type SafeOp": "It is an operation of Safe’s 4337 module in the form of a message (SafeOp). If your wallet is a signer of another Safe, this signature could approve an operation of that Safe.",
        "typed data of type SafeTx": "It is a Safe transaction in the form of a message (SafeTx). If your wallet is a signer of another Safe, this signature could approve a transaction of that Safe. Winterlock signs transactions only as transactions.",
        "typed data without a chain": "The local wallet requires a chainId in the typed domain.",
        "typed data, 16,001 bytes shown": "This typed message is too long to review on the phone.",
        "typed data, 33 levels": "The phone can’t show this typed message, so it doesn’t sign it.",
        "typed data, 8,001 characters": "The typed request is too large to review.",
        "unsigned domain value": "This message names its version without signing it. The phone doesn’t sign it.",
        "very long typed data": "The typed request is too large to review.",
        "zero-value call with no data": "This payment has no amount.",
      }
    `)
  })

  it('counts the message’s 8,000 characters as the phone does', () => {
    const typed = (list: Vector[], name: string) => {
      const { content } = readRequest(list.find(v => v.name === name)!.request, KEY) as VoteAsk
      const data = JSON.parse((content as { params: string[] }).params[1])
      return { data, form: () => phoneTypedData(data, hashTypedData(data)) }
    }
    const last = typed(accepted, WALLET)
    expect(JSON.parse(last.form())).toEqual(last.data)
    expect(typed(refused, 'typed data, 8,001 characters').form).toThrow('too long to review on the phone')
    expect(() => signerRequest(readRequest(accepted.find(v => v.name === WALLET)!.request, KEY), now)).toThrow('too large to review')
    expect([accepted.length, refused.length]).toEqual([79, 119])
  })

  it('names every vector it leaves to the phone’s reader', () => {
    expect(refused.map(v => v.name)).toEqual(expect.arrayContaining([...READER, ...MENDED]))
    for (const name of READER) {
      const v = refused.find(v => v.name === name)!
      expect(() => readRequest(v.request, KEY), name).toThrow()
    }
    for (const name of MENDED) {
      const v = refused.find(v => v.name === name)!
      const { bytes } = signerRequest(readRequest(v.request, KEY), now)
      expect(bytes).not.toBe(v.request)
      expect(signerRequest(readRequest(bytes, KEY), now).bytes).toBe(bytes)
    }
  })
})

describe('requests', () => {
  const pay = named('ETH payment') as VoteAsk
  const tx = pay.content as Extract<VoteAsk['content'], { to: Address }>
  const refuses = (ask: SignerAsk, why: string | RegExp) => expect(() => signerRequest(ask, now)).toThrow(why)

  it('stops at the phone’s size, chains and site names', () => {
    refuses({ ...pay, content: { ...tx, value: 0n, data: `0x12345678${'00'.repeat(fixture.maxBytes)}` } }, 'too large')
    refuses({ ...pay, chain: 1 }, 'network')
    refuses({ ...pay, chain: 31337 }, 'network')
    refuses({ ...pay, site: `https://${'a'.repeat(200)}` }, 'too long')
    refuses({ ...pay, site: 'https://\ud800' }, 'too long')
  })

  it('keeps the wallet’s other accounts out of typed data', () => {
    const typed = named('typed data') as VoteAsk
    const data = JSON.parse((typed.content as { params: string[] }).params[1])
    refuses({ ...typed, accounts: [data.domain.verifyingContract] }, /account|Safe/)
  })

  it('refuses a transaction’s hidden parts', () => {
    const change = (c: Partial<typeof tx>, why: string) => refuses({ ...pay, content: { ...tx, ...c } }, why)
    change({ baseGas: 1n }, 'fee that isn’t paid')
    change({ refundReceiver: pay.safe }, 'fee that isn’t paid')
    change({ nonce: 1n << 64n }, 'out of range')
    change({ to: zeroAddress }, '.')
    const transfer = (to: string, extra = '') => `0xa9059cbb${'0'.repeat(24)}${to.slice(2)}${'0'.repeat(63)}1${extra}` as Hex
    const token = `0x${'77'.repeat(20)}` as Address
    change({ to: token, value: 0n, data: transfer(pay.safe) }, 'recipient')
    change({ to: token, value: 0n, data: transfer(fixture.owner) }, 'recipient')
    change({ to: token, value: 1n, data: transfer(`0x${'88'.repeat(20)}`) }, 'ETH attached')
    change({ to: token, value: 0n, data: transfer(`0x${'88'.repeat(20)}`, '00') }, 'malformed')
  })
})

describe('typed data in the phone’s form', () => {
  const base = {
    types: { Order: [{ name: 'who', type: 'address' }, { name: 'amount', type: 'uint256' }, { name: 'legs', type: 'Leg[2]' }], Leg: [{ name: 'note', type: 'string' }, { name: 'id', type: 'bytes4' }, { name: 'on', type: 'bool' }, { name: 'd', type: 'int8' }] },
    primaryType: 'Order', domain: { name: 'Shop', chainId: 11155111 },
    message: { who: `0x${'ab'.repeat(20)}`, amount: '0x10', legs: [{ note: 'a', id: '0xAABBCCDD', on: true, d: -1 }, { note: 'ü', id: '0x00000000', on: false, d: '5' }] },
  }
  const form = (data: any) => JSON.parse(phoneTypedData(data, hashTypedData(data)))

  it('keeps the hash and spells everything out', () => {
    const out = form({ ...base, message: { ...base.message, unsigned: 'left out' } })
    expect(Object.keys(out)).toEqual(['types', 'primaryType', 'domain', 'message'])
    expect(out.types.EIP712Domain).toEqual([{ name: 'name', type: 'string' }, { name: 'chainId', type: 'uint256' }])
    expect(out.message.amount).toBe('16')
    expect(out.message.legs[0].id).toBe('0xaabbccdd')
    expect(out.message.unsigned).toBeUndefined()
    expect(hashTypedData(out)).toBe(hashTypedData(base as any))
  })

  it('counts nesting and shown bytes as the phone does', () => {
    const only = (type: string, deep: unknown, types = {}) =>
      ({ types: { Limit: [{ name: 'deep', type }], ...types }, primaryType: 'Limit', domain: base.domain, message: { deep } })
    const wrap = (n: number) => Array(n).fill(0).reduce(v => [v], 1 as unknown)
    const nested = (n: number) => only('uint8' + '[]'.repeat(n), wrap(n))
    expect(form(nested(32)).message.deep).toEqual(wrap(32))
    expect(() => form(nested(33))).toThrow('can’t show')
    // a struct is a level too
    const inside = (n: number) => only('Box', { v: wrap(n) }, { Box: [{ name: 'v', type: 'uint8' + '[]'.repeat(n) }] })
    form(inside(31))
    expect(() => form(inside(32))).toThrow('can’t show')
    // an empty array is a line of its path, its type and two bytes: 'deep[0]' + 'uint8[]' + '[]'
    const name = 'n'.repeat(120)
    const empty = (last: number) => ({
      types: { Limit: [{ name, type: 'uint8[][]' }, { name: 'text', type: 'string' }] }, primaryType: 'Limit', domain: base.domain,
      message: { [name]: Array(100).fill([]), text: 'é' + 'a'.repeat(last) },
    })
    const used = 10 * (120 + 3 + 7 + 2) + 90 * (120 + 4 + 7 + 2) + 'textstring'.length + 2
    form(empty(16_000 - used))
    expect(() => form(empty(16_001 - used))).toThrow('too long')
    // the domain has its own 16,000
    const named = (n: number) => ({ ...empty(16_000 - used), domain: { ...base.domain, name: 'a'.repeat(n) } })
    const rest = 'namestring'.length + 'chainIduint256'.length + '11155111'.length
    form(named(16_000 - rest))
    expect(() => form(named(16_001 - rest))).toThrow('too long')
  })

  it('refuses a hash other than the site’s', () => {
    expect(() => phoneTypedData(base as any, zeroHash)).toThrow('different message')
  })

  it.each([
    ['an inexact number', { message: { ...base.message, amount: 2 ** 60 } }],
    ['a wrong array length', { message: { ...base.message, legs: base.message.legs.slice(1) } }],
    ['a field left out', { message: { who: base.message.who, legs: base.message.legs } }],
    ['a short alias', { types: { ...base.types, Order: [{ name: 'who', type: 'uint' }] } }],
    ['an unknown type', { types: { Order: base.types.Order } }],
    ['a broken string', { message: { ...base.message, legs: [{ ...base.message.legs[0], note: '\ud800' }, base.message.legs[1]] } }],
    ['an unsigned domain value', { types: { ...base.types, EIP712Domain: [{ name: 'chainId', type: 'uint256' }] } }],
    ['another domain field', { types: { ...base.types, EIP712Domain: [{ name: 'chainId', type: 'uint256' }, { name: 'extra', type: 'string' }] }, domain: { ...base.domain, extra: 'x' } }],
  ])('refuses %s', (_, change) => {
    const data = { ...base, ...change }
    expect(() => phoneTypedData(data as any, zeroHash)).toThrow(/phone|exact/)
  })
})

describe('the phone’s replies', () => {
  const f = (n: number) => testKey(wasm, 'leanSphincsF', n)
  const o = (n: number) => testKey(wasm, 'leanSphincsOriginal', n)
  const manager = f(1)
  const as = (name: string, change: object = {}) =>
    signerRequest({ ...(named(name) as ManagementAsk), signer: { profile: 'leanSphincsF', material: manager.public }, ...change } as SignerAsk, now)

  it('reads a setup code', () => {
    const code = (key: Hex) => concatBytes([stringToBytes('WLS1'), new Uint8Array(Buffer.from(key.slice(2), 'hex'))])
    expect(readSetupCode(code(genesis))).toBe(genesis)
    expect(() => readSetupCode(code(zeroHash))).toThrow()
    expect(() => readSetupCode(code(genesis).slice(1))).toThrow('setup code')
    expect(() => readSetupCode(concatBytes([code(genesis), Uint8Array.of(0)]))).toThrow('setup code')
  })

  it('takes a reply of every kind, both signature types included', async () => {
    const made = f(2)
    const guardian = o(3)
    const pays = paymentKey(wasm, 4)
    const own = paymentKey160(wasm, 5)
    const cases = [
      { request: as('replacement that retires first'), keys: [manager, made, manager], material: made.public, made: made.public },
      { request: as('payment key held by the computer', { material: made.public }), keys: [manager], material: made.public },
      { request: as('guardian', { profile: 'leanSphincsOriginal', material: guardian.public }), keys: [manager], material: guardian.public },
      { request: as('enable key type 2'), keys: [manager] },
      { request: as('change of words on 11155111', { profile: 'leanSphincsOriginal' }), keys: [manager, guardian, guardian, own], material: guardian.public, made: guardian.public, words: own.public },
      { request: as('the words\' key, allowing its type'), keys: [manager, own, manager], words: own.public },
      { request: as('first payment key of type 1 with the words\' key'), keys: [manager, pays, manager, own], material: pays.public, made: pays.public, words: own.public },
      { request: as('retire the payment keys'), keys: [manager] },
      { request: as('guardian possession', { profile: 'leanSphincsOriginal', material: guardian.public }), keys: [guardian] },
      { request: as('release', { signer: { profile: 'leanSphincsOriginal', material: guardian.public } }), keys: [guardian] },
      { request: as('accept', { profile: 'leanSphincsF', material: manager.public }), keys: [manager] },
      ...['ETH payment', 'personal message, text', 'typed data'].map(name => ({
        request: signerRequest({ ...(named(name) as VoteAsk), key: pays.public }, now), keys: [pays],
      })),
    ] as { request: ReturnType<typeof as>; keys: (typeof manager)[]; material?: Hex; made?: Hex; words?: Hex }[]
    expect(new Set(cases.map(c => c.request.kind))).toEqual(new Set([1, 2, 3, 4, 5, 6, 7, 0x10, 0x11, 0x12]))
    for (const c of cases) {
      const bytes = await phoneReply(core, c.request, c.keys, c.material, c.made, c.words)
      const reply = await checkReply(core, c.request, bytes)
      expect([reply.material, reply.words]).toEqual([c.material, c.words])
      expect(reply.proofs.map(p => p.digest)).toEqual((await signerStatements(core, c.request, c.made, c.words)).map(s => s.digest))
      // one bit of the last proof
      const bad = bytes.slice()
      bad[bad.length - 1] ^= 1
      await expect(checkReply(core, c.request, bad)).rejects.toThrow('doesn’t hold')
    }
  }, 120_000)

  it('refuses a reply to another request, of another length, or with another key', async () => {
    const request = as('enable key type 2')
    const other = as('disable key type 2')
    const bytes = await phoneReply(core, request, [manager])
    expect(() => readReply(other, bytes)).toThrow('different request')
    expect(() => readReply(request, bytes.slice(0, -1))).toThrow('complete')
    expect(() => readReply(request, concatBytes([bytes, Uint8Array.of(0)]))).toThrow('complete')
    expect(() => readReply(request, bytes.slice(4))).toThrow('signer app')
    expect(() => readReply({ ...request }, bytes)).toThrow('wasn’t made here')
    // the right contents by a key that isn't the manager
    await expect(checkReply(core, request, await phoneReply(core, request, [f(9)]))).rejects.toThrow('doesn’t hold')

    const grant = as('first payment key on 11155111')
    const made = f(2)
    const reply = await phoneReply(core, grant, [manager, made], made.public, made.public)
    expect((await checkReply(core, grant, reply)).material).toBe(made.public)
    for (const key of [manager.public, zeroHash, genesis]) {
      const bad = reply.slice()
      bad.set(Buffer.from(key.slice(2), 'hex'), 37)
      expect(() => readReply(grant, bad)).toThrow('unexpected key')
    }
    // the manager signed for a key other than the one the reply names
    const swapped = reply.slice()
    swapped.set(Buffer.from(f(5).public.slice(2), 'hex'), 37)
    await expect(checkReply(core, grant, swapped)).rejects.toThrow('doesn’t hold')
  })

  it.each(['leanSphincs160', 'leanSphincsF'] as const)('pairs a device without the words by two requests for one place (%s)', async profile => {
    const lean = profile === 'leanSphincs160'
    const [made, another] = lean ? [paymentKey160(wasm, 6), paymentKey160(wasm, 7)] : [paymentKey(wasm, 6), paymentKey(wasm, 7)]
    const proof = lean ? 6_812 : 4_660
    const enrol = as('payment key of a device without the words, after a retirement', { profile })
    const { signer: _signer, ...place } = named('payment key of a device without the words, after a retirement') as ManagementAsk & { kind: 'enrol' }
    // The device: its key and one proof, that it holds it.
    const bytes = await phoneReply(core, enrol, [made], made.public, made.public)
    expect(bytes.length).toBe(37 + 32 + proof)
    const { material, proofs: [possession] } = await checkReply(core, enrol, bytes)
    expect(material).toBe(made.public)
    // Whoever has the words: the grant of that key, for the same place and deadline.
    const { digest: _, ...before } = place.head
    const grant = as('payment key held by another device that replaces the others', {
      ...place, kind: 'grant', holder: 'device', profile, material, retire: true, allow: lean,
      head: { digest: keccak256('0x01'), epoch: before.epoch - 1n, writes: 1n },
    })
    const reply = await checkReply(core, grant, await phoneReply(core, grant, [manager, manager, manager], material))
    expect(reply.proofs.map(p => p.op)).toEqual(lean ? [1, 3, 0] : [1, 3])
    // Both say the same of the key: what the device proves is what the phone's own key would.
    const own = as('payment key of a device without the words, after a retirement', { ...place, kind: 'grant', holder: 'phone', profile, material: zeroHash, retire: false })
    const [granted, held] = await signerStatements(core, own, made.public)
    expect({ op: possession.op, digest: possession.digest }).toEqual(held)
    expect(reply.proofs[0].digest).toBe(granted.digest)

    // The same proof under another key's name, under the manager's own, and for another deadline.
    const naming = (key: Hex) => {
      const forged = bytes.slice()
      forged.set(hexToBytes(key), 37)
      return checkReply(core, enrol, forged)
    }
    await expect(naming(another.public)).rejects.toThrow('doesn’t hold')
    await expect(naming(manager.public)).rejects.toThrow()
    const later = as('payment key of a device without the words, after a retirement', { profile, deadline: place.deadline + 1n })
    await expect(checkReply(core, later, bytes)).rejects.toThrow()
    // The phone's reply has to be for the key that was named.
    await expect(checkReply(core, grant, await phoneReply(core, grant, [manager, manager, manager], another.public))).rejects.toThrow()
  })

  it('takes the recovery words’ own key beside a payment key and in a change of words', async () => {
    const own = paymentKey160(wasm, 5)
    const pays = paymentKey160(wasm, 6)
    const next = f(2)
    // The longest reply: a new key of type 4 and the words' own.
    const pairing = as('first payment key with the words\' key on 11155111')
    const bytes = await phoneReply(core, pairing, [manager, pays, manager, own], pays.public, pays.public, own.public)
    expect([bytes.length, bytes.length <= fixture.maxBytes]).toEqual([23_045, true])
    const both = await checkReply(core, pairing, bytes)
    expect([both.material, both.words, both.proofs.map(p => p.op)]).toEqual([pays.public, own.public, [1, 2, 1, 2]])
    // Each half is what a request for that key alone signs, so its proofs serve either.
    const alone = async (name: string, made?: Hex, words?: Hex) => (await signerStatements(core, as(name), made, words)).map(s => s.digest)
    expect(both.proofs.map(p => p.digest)).toEqual([
      ...await alone('first payment key of type 4', pays.public), ...await alone('the words\' key by itself on 11155111', undefined, own.public),
    ])

    // A change of words: the next manager grants its words' key. The old one's grant doesn't hold.
    const change = as('change of words on 11155111')
    const reply = await phoneReply(core, change, [manager, next, next, own], next.public, next.public, own.public)
    expect(reply.length).toBe(20_893)
    expect(await checkReply(core, change, reply)).toMatchObject({ material: next.public, words: own.public })
    await expect(checkReply(core, change, await phoneReply(core, change, [manager, next, manager, own], next.public, next.public, own.public))).rejects.toThrow('doesn’t hold')

    // The words' key is none of the wallet's others.
    const at = 37 + 32 + 4_660 + 6_812
    for (const key of [manager.public, genesis, pays.public, zeroHash]) {
      const bad = bytes.slice()
      bad.set(hexToBytes(key), at)
      expect(() => readReply(pairing, bad)).toThrow('unexpected key')
    }
    expect(() => readReply(pairing, bytes.slice(0, at))).toThrow('complete')
    expect(() => signerStatements(core, pairing, pays.public)).toThrow('payment key is missing')

    // What a reader alone would meet is refused before it is written: the key with a retirement, or
    // with a type to allow, or without its place.
    const refuses = (change: object) => expect(() => as('first payment key with the words\' key on 11155111', change)).toThrow('comes only with')
    refuses({ retire: true })
    refuses({ allow: true })
  }, 120_000)

  it('takes a removal’s proofs in their order, each for its own place', async () => {
    const remove = as('remove a device\'s keys for shared Safes')
    const [first, second] = (await signerStatements(core, remove)).map(s => s.digest)
    expect(first).not.toBe(second)
    const bytes = await phoneReply(core, remove, [manager, manager])
    expect(bytes.length).toBe(37 + 2 * 4_660)
    const { material, proofs } = await checkReply(core, remove, bytes)
    expect([material, proofs.map(p => [p.op, p.digest])]).toEqual([undefined, [[1, first], [1, second]]])
    const swapped = concatBytes([bytes.slice(0, 37), bytes.slice(37 + 4_660), bytes.slice(37, 37 + 4_660)])
    await expect(checkReply(core, remove, swapped)).rejects.toThrow('doesn’t hold')
    await expect(checkReply(core, remove, bytes.slice(0, -4_660))).rejects.toThrow('isn’t complete')
  })

  it('takes the proofs of a key of type 4 by their own size and check', async () => {
    const made = paymentKey160(wasm, 6)
    const other = paymentKey160(wasm, 7)
    // The phone's own key of the type, in place of the keys before it: the manager's grant and
    // retirement, 4,660 bytes each, and the new key's possession, 6,812.
    const replaced = as('replacement of type 4 that retires first')
    const bytes = await phoneReply(core, replaced, [manager, made, manager], made.public, made.public)
    expect(bytes.length).toBe(37 + 32 + 4_660 + 6_812 + 4_660)
    const reply = await checkReply(core, replaced, bytes)
    expect(reply.material).toBe(made.public)
    expect(reply.proofs.map(p => (p.proof.length - 2) / 2)).toEqual([4_660, 6_812, 4_660])
    const possession = 37 + 32 + 4_660
    // one bit of the possession proof's public key, and of its signature
    for (const at of [possession, possession + 6_811]) {
      const bad = bytes.slice()
      bad[at] ^= 1
      await expect(checkReply(core, replaced, bad)).rejects.toThrow('doesn’t hold')
    }
    // another key's possession under this key's name: its public key doesn't hash to the name
    const others = await phoneReply(core, replaced, [manager, other, manager], other.public, other.public)
    const spliced = bytes.slice()
    spliced.set(others.subarray(possession, possession + 6_812), possession)
    await expect(checkReply(core, replaced, spliced)).rejects.toThrow('doesn’t hold')
    // a proof of the manager's size where the key's belongs
    expect(() => readReply(replaced, bytes.slice(0, -2_152))).toThrow('complete')

    // What only the manager signs: a key of the type that the computer holds, and the member's
    // permission for the type.
    const held = as('payment key of type 4 held by the computer', { material: made.public })
    expect((await checkReply(core, held, await phoneReply(core, held, [manager], made.public))).material).toBe(made.public)
    const allow = as('enable key type 4')
    expect((await checkReply(core, allow, await phoneReply(core, allow, [manager]))).proofs).toHaveLength(1)

    // One request that also allows the key's type: the manager's proof for it comes last, and
    // is what a request to enable the type signs under the same deadline.
    const allowing = as('replacement of type 4 that retires first, allowing the type')
    const all = await phoneReply(core, allowing, [manager, made, manager, manager], made.public, made.public)
    expect(all.length).toBe(20_861)
    const read = await checkReply(core, allowing, all)
    expect(read.proofs.map(p => (p.proof.length - 2) / 2)).toEqual([4_660, 6_812, 4_660, 4_660])
    const { deadline } = named('replacement of type 4 that retires first, allowing the type') as ManagementAsk
    const enable = signerRequest({ ...(named('enable key type 4') as ManagementAsk), signer: { profile: 'leanSphincsF', material: manager.public }, deadline }, now)
    expect((await signerStatements(core, allowing, made.public)).at(-1)).toEqual((await signerStatements(core, enable))[0])
    expect(read.proofs.at(-1)!.proof).toBe(toHex((await phoneReply(core, enable, [manager])).subarray(37)))
    // the same grant without it: every other statement is the same, so its proofs serve both
    expect((await signerStatements(core, allowing, made.public)).slice(0, 3)).toEqual(await signerStatements(core, replaced, made.public))
    for (const bad of [all.slice(0, -4_660), Uint8Array.from(all, (b, i) => i === all.length - 1 ? b ^ 1 : b)])
      await expect(checkReply(core, allowing, bad)).rejects.toThrow(/complete|doesn’t hold/)
    // by the payment key in the manager's place
    await expect(checkReply(core, allowing, await phoneReply(core, allowing, [manager, made, manager, f(9)], made.public, made.public))).rejects.toThrow('doesn’t hold')
    // the flag is for a payment key of another type than the manager's, and never a guardian's
    expect(() => as('first payment key on 11155111', { allow: true })).toThrow('always allowed')
    expect(() => as('payment key held by the computer', { allow: true })).toThrow('always allowed')
    expect(() => as('guardian', { allow: true })).toThrow('only get the right to recover')
    expect(named('first payment key on 11155111')).toMatchObject({ retire: false, allow: false })

    // A vote by the key. The request is the same bytes: the key's type isn't in it.
    const ask = named('ETH payment') as VoteAsk
    const pay = signerRequest({ ...ask, key: made.public, profile: 'leanSphincs160' }, now)
    expect(pay.bytes).toBe(signerRequest({ ...ask, key: made.public }, now).bytes)
    const vote = await phoneReply(core, pay, [made])
    expect((await checkReply(core, pay, vote)).proofs[0].proof).toHaveLength(2 + 2 * 6_812)
    await expect(checkReply(core, pay, await phoneReply(core, pay, [other]))).rejects.toThrow('doesn’t hold')
    // read as a leanSPHINCS-f key's vote, the reply has the wrong size
    expect(() => readReply(signerRequest({ ...ask, key: made.public }, now), vote)).toThrow('complete')
    expect(() => signerRequest({ ...ask, key: made.public, profile: 'leanSphincsOriginal' as never }, now)).toThrow('can’t have this key type')
  }, 120_000)
})

it('takes only the number from the vectors file, for the bundle’s sake', () => {
  const source = readFileSync(new URL('../src/lib/signer-request.ts', import.meta.url), 'utf8')
  expect(source).toContain("import { maxBytes } from '../../../android/rust/fixtures/signer_requests.json'")
  expect(toHex(fixture.maxBytes)).toBe('0x6000')
})
