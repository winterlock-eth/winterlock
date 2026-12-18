// A queue's confirmations checked as the Safe checks them (src/lib/confirmations.ts): one test per
// kind of lie a queue can tell (a wrong hash, a forged confirmation, a removed owner, a duplicate),
// then each signature type on its own. The chain is a stand-in that answers eth_getCode and the
// eth_calls the checks make: a contract owner's isValidSignature in both of Safe's forms, the
// Safe's approvedHashes, and its checkNSignatures for a Winterlock signer's vote, which the
// stand-in takes only at the nonce it was signed for + 1, as FlatSafeOwner does. No network.

import { type Address, HttpRequestError, TimeoutError, concat, createPublicClient, custom, decodeFunctionData, encodeFunctionResult, getAddress, hexToBigInt, keccak256, parseAbi, toFunctionSelector, toHex } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { type Ctx, type SafeState, isMemberCode } from '../src/lib/chain'
import { CHAINS } from '../src/lib/chains'
import { type Listed, asksByHash, checkConfirmations, safeTxData } from '../src/lib/confirmations'
import { type Hex, putSetting } from '../src/lib/db'
import { collect, queue, safeTxHash } from '../src/lib/flows'
import { hideable, listedCounts, signatureView } from '../src/lib/queue-view'
import { contractSignature, pack, parseSignature, safeTx, toService } from '../src/lib/safe'
import manifest from '../../contracts/flat-owner.json'
import { directCore, freshDb } from './helpers'

const core = directCore()
const CHAIN = CHAINS[0].id
const SAFE = getAddress('0x00000000000000000000000000000000000005af')
/** a contract owner (a Winterlock owner, say) and one with no code */
const CONTRACT = getAddress('0x00000000000000000000000000000000000000c1')
const NO_CODE = getAddress('0x00000000000000000000000000000000000000c2')
/** a Winterlock signer: a flat member's code, the ERC-1167 proxy and a 32-byte genesis key */
const FLAT = getAddress('0x00000000000000000000000000000000000000f1')
const MEMBER_CODE = concat([manifest.member.runtimePrefix as Hex, keccak256('0xf1')])
/** the member's proxy with an all-zero key: no member has it (FlatMember refuses it, and
 * FlatSafeOwner reads it as no genesis), so it is an ordinary contract */
const ZERO_KEY = getAddress('0x00000000000000000000000000000000000000f0')
const ZERO_KEY_CODE = concat([manifest.member.runtimePrefix as Hex, toHex(0n, { size: 32 })])
const alice = privateKeyToAccount(generatePrivateKey())
const bob = privateKeyToAccount(generatePrivateKey())
/** an owner removed from the Safe before these were read */
const removed = privateKeyToAccount(generatePrivateKey())
const stranger = privateKeyToAccount(generatePrivateKey())

/** The contract owner's signature data for a SafeTx: the stand-in accepts this and nothing else. */
const goodData = (hash: Hex) => keccak256(concat(['0xc1', hash]))
/** The Winterlock signer's vote for a SafeTx at `nonce`: the stand-in's Safe takes it only from its
 * checkNSignatures, while its nonce is `nonce` + 1. */
const flatData = (hash: Hex, nonce: bigint) => keccak256(concat(['0xf1', hash, toHex(nonce, { size: 32 })]))

const ABI = parseAbi([
  'function isValidSignature(bytes32 hash, bytes signature) view returns (bytes4)',
  'function isValidSignature(bytes data, bytes signature) view returns (bytes4)',
  'function approvedHashes(address owner, bytes32 hash) view returns (uint256)',
])
const CHECKS = parseAbi([
  'function checkNSignatures(bytes32 dataHash, bytes data, bytes signatures, uint256 requiredSignatures) view',
  'function checkNSignatures(address executor, bytes32 dataHash, bytes signatures, uint256 requiredSignatures) view',
])

/** The chain: CONTRACT has code and checks its signature in either form; the Safe approved
 * `approved` hashes for alice. Records the calls it answered. `fail`: the endpoint's error for a
 * method, where it gives one (asked once, never again). */
function chain(approved: Hex[] = [], fail?: (method: string) => Error | undefined) {
  const calls: { to: string; fn: string; nonce?: bigint }[] = []
  const ctx: Ctx = {
    chain: CHAINS[0],
    rpcUrl: 'test',
    client: createPublicClient({
      transport: custom({
        async request({ method, params }) {
          const p = params as any[]
          const failed = fail?.(method)
          if (failed) throw failed
          if (method === 'eth_getCode') return getAddress(p[0]) === CONTRACT || getAddress(p[0]) === SAFE ? '0x6000' : getAddress(p[0]) === FLAT ? MEMBER_CODE : getAddress(p[0]) === ZERO_KEY ? ZERO_KEY_CODE : '0x'
          if (method !== 'eth_call') throw new Error(`unexpected ${method}`)
          const to = getAddress(p[0].to)
          // the Winterlock signer answers the Safe alone: no call to it from outside counts
          if (to === FLAT) throw new Error('execution reverted')
          if (to !== CONTRACT && to !== SAFE) return '0x'
          if (to === SAFE && CHECKS.some((f) => p[0].data.startsWith(toFunctionSelector(f)))) {
            const d = decodeFunctionData({ abi: CHECKS, data: p[0].data })
            // v1.5.0's form: an executor first
            const byHash = (d.args[0] as string).length === 42
            const [dataHash, signatures] = (byHash ? [d.args[1], d.args[2]] : [d.args[0], d.args[2]]) as [Hex, Hex]
            // the Safe's nonce as the call's state override sets it, else the Safe's own
            const diff = Object.entries((p[2] ?? {}) as Record<string, { stateDiff?: Record<string, Hex> }>).find(([a]) => getAddress(a) === SAFE)?.[1].stateDiff
            const nonce = diff?.[toHex(5n, { size: 32 })] ? hexToBigInt(diff[toHex(5n, { size: 32 })]) : 4n
            calls.push({ to, fn: `checkNSignatures(${byHash ? 'address' : 'bytes32'})`, nonce })
            const one = parseSignature(signatures)
            if (one.owner !== FLAT || toHex(one.data) !== flatData(dataHash, nonce - 1n)) throw new Error('execution reverted')
            return '0x'
          }
          const d = decodeFunctionData({ abi: ABI, data: p[0].data })
          calls.push({ to, fn: `${d.functionName}(${typeof d.args[0] === 'string' && d.args[0].length === 66 ? 'bytes32' : d.functionName === 'approvedHashes' ? 'address' : 'bytes'})` })
          if (d.functionName === 'approvedHashes') {
            const [owner, h] = d.args as [Address, Hex]
            return encodeFunctionResult({ abi: ABI, functionName: 'approvedHashes', result: getAddress(owner) === alice.address && approved.includes(h) ? 1n : 0n })
          }
          const [first, sig] = d.args as [Hex, Hex]
          // the hash form gets the SafeTx hash; the data form the 66 bytes whose keccak it is
          const hash = first.length === 66 ? first : keccak256(first)
          if (sig.toLowerCase() !== goodData(hash)) throw new Error('execution reverted')
          return first.length === 66 ? '0x1626ba7e00000000000000000000000000000000000000000000000000000000' : '0x20c13b0b00000000000000000000000000000000000000000000000000000000'
        },
      }, fail ? { retryCount: 0 } : undefined),
    }) as unknown as Ctx['client'],
  }
  return { ctx, calls }
}

const STATE: SafeState = { nonce: 4, threshold: 2, owners: [CONTRACT, NO_CODE, alice.address, bob.address], version: '1.4.1' }
const TX = safeTx({ to: getAddress('0x00000000000000000000000000000000000000b0'), value: 10n ** 16n, nonce: 4n })
const HASH = await safeTxHash(core, CHAIN, SAFE, TX)

const contractConf = (owner: Address, data: Hex): Listed => ({ owner, signature: contractSignature(owner, Uint8Array.from(Buffer.from(data.slice(2), 'hex'))) })
const ecdsa = async (who: typeof alice, hash: Hex = HASH, label: Address = who.address): Promise<Listed> => ({ owner: label, signature: await who.sign({ hash }) })
/** eth_sign: the Ethereum message prefix over the hash, v raised by 4 (Safe's form) */
async function ethSign(who: typeof alice, hash: Hex = HASH): Promise<Listed> {
  const s = Buffer.from((await who.signMessage({ message: { raw: hash } })).slice(2), 'hex')
  s[64] += 4
  return { owner: who.address, signature: toHex(s) }
}
/** an approved hash: r = the owner, v = 1 */
const approvedConf = (owner: Address): Listed => ({ owner, signature: concat([`0x${owner.slice(2).padStart(64, '0')}`, toHex(new Uint8Array(32)), '0x01']) })

const check = (ctx: Ctx, listed: Listed[], hash: Hex = HASH, state = STATE, tx = TX) => checkConfirmations(ctx, SAFE, tx, hash, HASH, state, listed)

describe('a queue’s lies', () => {
  it('a wrong hash: fields that don’t hash to it count nothing, even with signatures over that hash', async () => {
    const { ctx, calls } = chain()
    const other = await safeTxHash(core, CHAIN, SAFE, { ...TX, value: 1n })
    const c = await check(ctx, [contractConf(CONTRACT, goodData(other)), await ecdsa(alice, other)], other)
    expect(c.hashOk).toBe(false)
    expect(c.sigs).toEqual([])
    expect(c.list.map((x) => [x.counts, x.why])).toEqual([
      [false, 'wrong-hash'],
      [false, 'wrong-hash'],
    ])
    // nothing was asked of the chain for them
    expect(calls).toEqual([])
  })

  it('a forged confirmation: an ECDSA signature that recovers to no signer, a contract signature its signer refuses', async () => {
    const { ctx } = chain()
    const c = await check(ctx, [await ecdsa(stranger, HASH, alice.address), contractConf(CONTRACT, keccak256('0x01')), await ecdsa(alice, keccak256('0x02'))])
    expect(c.list.map((x) => [x.counts, x.why])).toEqual([
      [false, 'invalid'],
      [false, 'invalid'],
      [false, 'invalid'],
    ])
    // the signer is what the signature recovers to, never the queue's label
    expect(c.list[0].signer).toBe(stranger.address)
    expect(c.sigs).toEqual([])
  })

  it('a removed signer: a valid signature by a key the Safe no longer lists doesn’t count', async () => {
    const { ctx } = chain()
    const c = await check(ctx, [await ecdsa(removed), contractConf(getAddress('0x00000000000000000000000000000000000000c3'), goodData(HASH)), await ecdsa(alice)])
    expect(c.list.map((x) => [x.counts, x.why])).toEqual([
      [false, 'not-owner'],
      [false, 'not-owner'],
      [true, undefined],
    ])
    expect(c.sigs.map((s) => s.owner)).toEqual([alice.address])
  })

  it('a duplicate: the same confirmation twice, or two of one signer, count once', async () => {
    const { ctx } = chain()
    const a = await ecdsa(alice)
    const c = await check(ctx, [a, { ...a, held: ['service'] }, await ethSign(alice), contractConf(CONTRACT, goodData(HASH)), contractConf(CONTRACT, goodData(HASH))])
    expect(c.list.map((x) => [x.counts, x.why])).toEqual([
      [true, undefined],
      [false, 'duplicate'],
      [false, 'duplicate'],
      [true, undefined],
      [false, 'duplicate'],
    ])
    expect(c.sigs).toHaveLength(2)
    expect(c.threshold).toBe(2)
  })
})

describe('each signature by its type', () => {
  it('a contract signature: the signer must have code, and answers as the Safe’s version asks it', async () => {
    const { ctx, calls } = chain()
    const c = await check(ctx, [contractConf(NO_CODE, goodData(HASH)), contractConf(CONTRACT, goodData(HASH))])
    expect(c.list.map((x) => [x.counts, x.why, x.kind])).toEqual([
      [false, 'no-code', 'contract'],
      [true, undefined, 'contract'],
    ])
    // Safe v1.4.1 asks isValidSignature(bytes, bytes) with the 66 bytes
    expect(calls).toEqual([{ to: CONTRACT, fn: 'isValidSignature(bytes)' }])
    const v15 = chain()
    expect((await check(v15.ctx, [contractConf(CONTRACT, goodData(HASH))], HASH, { ...STATE, version: '1.5.0' })).sigs).toHaveLength(1)
    expect(v15.calls).toEqual([{ to: CONTRACT, fn: 'isValidSignature(bytes32)' }])
  })

  it('an approved hash counts only when the Safe holds the approval on chain', async () => {
    expect((await check(chain().ctx, [approvedConf(alice.address)])).list[0]).toMatchObject({ counts: false, why: 'not-approved', kind: 'approved-hash' })
    expect((await check(chain([HASH]).ctx, [approvedConf(alice.address)])).list[0]).toMatchObject({ counts: true, kind: 'approved-hash', signer: alice.address })
    expect((await check(chain([HASH]).ctx, [approvedConf(stranger.address)])).list[0]).toMatchObject({ counts: false, why: 'not-owner' })
  })

  it('ECDSA and eth_sign recover here; other forms aren’t read', async () => {
    const { ctx } = chain()
    const c = await check(ctx, [await ecdsa(alice), await ethSign(bob), { owner: bob.address, signature: '0x1234' }, { owner: bob.address, signature: null }, { owner: bob.address, signature: toHex(new Uint8Array(65)) }])
    expect(c.list.map((x) => [x.counts, x.why, x.kind])).toEqual([
      [true, undefined, 'ecdsa'],
      [true, undefined, 'eth-sign'],
      [false, 'unreadable', undefined],
      [false, 'unreadable', undefined],
      [false, 'unreadable', undefined],
    ])
  })

  it('the signatures that count make a blob in the signers’ order, ECDSA as is, contract data at its offset', async () => {
    const { ctx } = chain()
    const c = await check(ctx, [await ecdsa(bob), contractConf(CONTRACT, goodData(HASH)), await ecdsa(alice)])
    const owners = c.sigs.map((s) => s.owner)
    expect(owners).toEqual([...owners].sort((a, b) => (BigInt(a) < BigInt(b) ? -1 : 1)))
    expect(c.sigs.find((s) => s.owner === CONTRACT)).toMatchObject({ contract: true })
    expect(pack(c.sigs).length).toBe(2 + 2 * (65 * 3 + 32 + 32))
  })

  it('the 66 bytes hash to the core’s SafeTx hash; v1.5.0 on asks by hash', () => {
    expect(keccak256(safeTxData(CHAIN, SAFE, TX))).toBe(HASH)
    expect(asksByHash('1.4.1')).toBe(false)
    expect(asksByHash('1.3.0')).toBe(false)
    expect(asksByHash('?')).toBe(false)
    expect(asksByHash('1.5.0')).toBe(true)
  })
})

describe('a Winterlock signer’s vote, counted as the Safe counts it in execTransaction', () => {
  const FLAT_STATE: SafeState = { ...STATE, owners: [...STATE.owners, FLAT] }
  const vote = (hash: Hex, nonce: bigint) => contractConf(FLAT, flatData(hash, nonce))

  it('is asked through the Safe’s checkNSignatures, its nonce set to the transaction’s + 1, never of the signer itself', async () => {
    const { ctx, calls } = chain()
    const c = await check(ctx, [vote(HASH, 4n)], HASH, FLAT_STATE)
    expect(c.list[0]).toMatchObject({ counts: true, kind: 'contract', signer: FLAT })
    expect(c.sigs).toEqual([{ owner: FLAT, data: expect.any(Uint8Array), contract: true }])
    expect(calls).toEqual([{ to: SAFE, fn: 'checkNSignatures(bytes32)', nonce: 5n }])
    // Safe v1.5.0 asks it with an executor
    const v15 = chain()
    expect((await check(v15.ctx, [vote(HASH, 4n)], HASH, { ...FLAT_STATE, version: '1.5.0' })).sigs).toHaveLength(1)
    expect(v15.calls).toEqual([{ to: SAFE, fn: 'checkNSignatures(address)', nonce: 5n }])
  })

  it('counts at a later nonce, as the Safe will once its turn comes', async () => {
    const later = safeTx({ ...TX, nonce: 6n })
    const hash = await safeTxHash(core, CHAIN, SAFE, later)
    const { ctx, calls } = chain()
    const c = await checkConfirmations(ctx, SAFE, later, hash, hash, FLAT_STATE, [vote(hash, 6n)])
    expect(c.sigs).toHaveLength(1)
    expect(calls).toEqual([{ to: SAFE, fn: 'checkNSignatures(bytes32)', nonce: 7n }])
  })

  it('a forged vote, one for another nonce and one at a nonce the Safe has used count nowhere', async () => {
    const { ctx } = chain()
    const c = await check(ctx, [vote(keccak256('0x01'), 4n), vote(HASH, 5n)], HASH, FLAT_STATE)
    expect(c.list.map((x) => [x.counts, x.why])).toEqual([
      [false, 'invalid'],
      [false, 'invalid'],
    ])
    // the Safe's nonce is past it: nothing is asked, as the Safe never stands there again
    const stale = chain()
    const used = await check(stale.ctx, [vote(HASH, 4n)], HASH, { ...FLAT_STATE, nonce: 5 })
    expect(used.list[0]).toMatchObject({ counts: false, why: 'invalid', signer: FLAT })
    expect(stale.calls).toEqual([])
  })

  it('a check the endpoint doesn’t answer as asked (a rate limit, a time-out, no stateOverride) leaves a vote not checked: not refused, not counted', async () => {
    const endpoint = [
      new HttpRequestError({ url: 'https://rpc.example', status: 429, body: {}, details: 'Too Many Requests' }),
      new TimeoutError({ url: 'https://rpc.example', body: {} }),
      // an endpoint that takes no state override
      Object.assign(new Error('too many arguments, want at most 2'), { code: -32602 }),
    ]
    for (const error of endpoint) {
      // every eth_call fails: the vote's checkNSignatures, a contract owner's isValidSignature, the
      // Safe's approvedHashes; ECDSA needs no call, and still counts
      const { ctx } = chain([HASH], (m) => (m === 'eth_call' ? error : undefined))
      const c = await check(ctx, [vote(HASH, 4n), contractConf(CONTRACT, goodData(HASH)), approvedConf(alice.address), await ecdsa(bob)], HASH, FLAT_STATE)
      expect(c.list.map((x) => [x.signer, x.counts, x.why])).toEqual([
        [FLAT, false, 'unchecked'],
        [CONTRACT, false, 'unchecked'],
        [alice.address, false, 'unchecked'],
        [bob.address, true, undefined],
      ])
      expect(c.sigs.map((s) => s.owner)).toEqual([bob.address])
      // the screens: not checked, neither valid nor called forged, and the entry not offered to hide
      const views = c.list.map((x) => signatureView(x, FLAT_STATE.owners, ''))
      expect(views.map((v) => [v.verdict, v.valid, v.forged])).toEqual([
        ['not-checked', false, false],
        ['not-checked', false, false],
        ['not-checked', false, false],
        ['counts', true, false],
      ])
      expect(listedCounts(views)).toEqual({ invalid: 0, forged: 0, duplicate: 0, unchecked: 3 })
      expect(hideable({ hashOk: true, hash: HASH, service: { safeTxHash: HASH }, confirmations: 0, signatures: views.slice(0, 3) })).toBe(false)
    }
    // the owner's code unread: not checked either, never "no code"
    const { ctx } = chain([], (m) => (m === 'eth_getCode' ? new TimeoutError({ url: 'https://rpc.example', body: {} }) : undefined))
    expect((await check(ctx, [vote(HASH, 4n)], HASH, FLAT_STATE)).list[0]).toMatchObject({ counts: false, why: 'unchecked', signer: FLAT })
    // a revert is the chain's refusal: the same vote at another nonce, and a forged one
    const { ctx: live } = chain()
    expect((await check(live, [vote(HASH, 5n), vote(keccak256('0x01'), 4n)], HASH, FLAT_STATE)).list.map((x) => [x.counts, x.why])).toEqual([
      [false, 'invalid'],
      [false, 'invalid'],
    ])
  })

  it('the member’s code with an all-zero key isn’t a Winterlock signer: its signature is asked of it as any contract’s', async () => {
    expect([isMemberCode(MEMBER_CODE), isMemberCode(ZERO_KEY_CODE), isMemberCode(MEMBER_CODE.slice(0, -2)), isMemberCode('0x6000')]).toEqual([true, false, false, false])
    const { ctx, calls } = chain()
    const c = await check(ctx, [contractConf(ZERO_KEY, flatData(HASH, 4n))], HASH, { ...STATE, owners: [...STATE.owners, ZERO_KEY] })
    // it answers no isValidSignature: refused, and the Safe's checkNSignatures never asked
    expect(c.list[0]).toMatchObject({ counts: false, why: 'invalid', signer: ZERO_KEY })
    expect(calls).toEqual([])
  })
})

describe('the Safe’s queue screen and a transaction’s signatures, from two queues that lie', () => {
  afterEach(() => vi.unstubAllGlobals())

  it('counts only what the checks find, out of the threshold read on chain', async () => {
    const SAFE_ABI_READS = parseAbi(['function nonce() view returns (uint256)', 'function getThreshold() view returns (uint256)', 'function getOwners() view returns (address[])', 'function VERSION() view returns (string)'])
    const RPC = 'http://rpc.test'
    const RELAYER = 'https://relayer.test'
    const QUEUE = `${RELAYER}/queue/${CHAIN}/api`
    const SERVICE = CHAINS[0].service
    // a 2-of-2 Safe of alice and bob
    const owners = [alice.address, bob.address]
    const other = safeTx({ to: getAddress('0x00000000000000000000000000000000000000b1'), value: 5n, nonce: 5n })
    const row = (t: typeof TX, hash: Hex, confirmations: Listed[]) => ({
      safe: SAFE,
      ...toService(t),
      safeTxHash: hash,
      isExecuted: false,
      confirmations: confirmations.map((c) => ({ owner: c.owner, signature: c.signature, signatureType: 'EOA' })),
    })
    const a = await ecdsa(alice)
    // the relayer's queue: alice's, a forgery under bob's name, alice's again
    const relayerRows = [row(TX, HASH, [a, await ecdsa(stranger, HASH, bob.address), a])]
    // Safe's service: the same with a removed owner's signature, and fields under another hash
    const serviceRows = [row(TX, HASH, [await ecdsa(removed)]), row(other, HASH.replace(/.$/, (c) => (c === '0' ? '1' : '0')) as Hex, [await ecdsa(alice, await safeTxHash(core, CHAIN, SAFE, other))])]
    const page = (rows: unknown[]) => new Response(JSON.stringify({ count: rows.length, next: null, previous: null, results: rows }), { status: 200 })
    vi.stubGlobal('fetch', async (input: string, init?: RequestInit) => {
      const url = String(input)
      if (url.replace(/\/$/, "") === RPC) {
        const { id, method, params } = JSON.parse(String(init!.body))
        const ok = (result: unknown) => new Response(JSON.stringify({ jsonrpc: '2.0', id, result }), { status: 200 })
        if (method === 'eth_chainId') return ok(toHex(CHAIN))
        if (method === 'eth_blockNumber') return ok('0x10')
        if (method === 'eth_getCode') return ok(getAddress(params[0]) === SAFE ? '0x6000' : '0x')
        const d = decodeFunctionData({ abi: SAFE_ABI_READS, data: params[0].data })
        const result = { nonce: 4n, getThreshold: 2n, getOwners: owners, VERSION: '1.4.1' }[d.functionName]
        return ok(encodeFunctionResult({ abi: SAFE_ABI_READS, functionName: d.functionName, result } as never))
      }
      if (url === `${RELAYER}/`) return new Response(JSON.stringify({ chains: [{ chainId: CHAIN, name: 'Sepolia', currencies: {}, queue: `/queue/${CHAIN}/api` }], feeAccount: alice.address, feeUsd: '0', usdDecimals: 6 }), { status: 200 })
      if (url.startsWith(`${QUEUE}/v2/safes/`)) return page(relayerRows)
      if (url.startsWith(`${QUEUE}/v2/multisig-transactions/`)) return new Response(JSON.stringify(relayerRows[0]), { status: 200 })
      if (url.startsWith(`${SERVICE}/v2/safes/`)) return page(serviceRows)
      if (url.startsWith(`${SERVICE}/v2/multisig-transactions/`)) return new Response(JSON.stringify(serviceRows[0]), { status: 200 })
      throw new Error(`unexpected fetch ${url}`)
    })
    const { db } = await freshDb()
    await putSetting(db, `rpc:${CHAIN}`, RPC)
    await putSetting(db, 'relayer', RELAYER)
    const env = { db, core }

    const q = await queue(env, { owner: bob.address }, CHAIN, SAFE, 4)
    expect(q.away).toEqual([])
    const [first, second] = q.items
    expect(first).toMatchObject({ hash: HASH, hashOk: true, confirmations: 1, mine: false, held: ['relayer', 'service'] })
    // the forgery, the duplicate and the removed owner's
    expect(first.notCounted).toBe(3)
    expect(second).toMatchObject({ hashOk: false, confirmations: 0, notCounted: 1 })

    const c = await collect(env, CHAIN, SAFE, HASH)
    expect(c.hashOk).toBe(true)
    expect(c.threshold).toBe(2)
    expect(c.sigs.map((s) => s.owner)).toEqual([alice.address])
    expect(c.checked.map((x) => [x.signer, x.counts, x.why])).toEqual([
      [alice.address, true, undefined],
      [stranger.address, false, 'invalid'],
      [alice.address, false, 'duplicate'],
      [removed.address, false, 'not-owner'],
    ])
    // a forged ECDSA signature isn't a valid signature of anyone the Safe lists
    expect(c.refused).toEqual([stranger.address, removed.address])
  })
})
