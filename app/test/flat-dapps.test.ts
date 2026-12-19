import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Hex, getAddress, hashMessage, hashTypedData, parseAbi, toHex, zeroHash } from 'viem'
import { expect, it } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all } from '../src/lib/db'
import { type FlatAsk, flatDapps, flatSiteMessage } from '../src/lib/flat-dapps'
import { connectFlat, replaceFlatDevice, setupFlat } from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { directCore, freshDb, wasm } from './flat-helpers'

const ORIGIN = 'https://local.example'
const CHAIN = 31337
const sample = {
  owner: getAddress('0x0000000000000000000000000000000000004321'),
  safe: getAddress('0x0000000000000000000000000000000000001234'),
  registration: zeroHash, balance: 0n, nonce: 0n,
}
const mail = {
  types: { Mail: [{ name: 'text', type: 'string' }] },
  primaryType: 'Mail', message: { text: 'a local message' }, domain: { chainId: CHAIN },
} as const

it('decodes both parameter orders, refuses raw hashes, old methods, wrong accounts and truncated reviews', () => {
  const personal = (params: unknown[]) => flatSiteMessage(sample, CHAIN, 'personal_sign', params)
  const expected = { method: 'personal_sign', hash: hashMessage('hello'), body: 'hello', permit: false, view: { text: 'hello' } }
  expect(personal([sample.safe, toHex('hello')])).toEqual(expected)
  expect(personal(['hello', sample.safe])).toEqual(expected)
  expect(() => personal([zeroHash, sample.safe])).toThrow('32-byte')
  expect(() => personal(['hello', sample.owner])).toThrow('site’s Safe')
  expect(() => personal(['hello', sample.safe, 1])).toThrow('one message')
  expect(() => personal(['a'.repeat(2001), sample.safe])).toThrow('2000 bytes')
  expect(() => flatSiteMessage(sample, CHAIN, 'eth_sign', [sample.safe, 'hello'])).toThrow('supports only')
})

it('requires a local EIP-712 domain, rejects Safe operations and keeps the owner address private', () => {
  const typed = (data: object) => flatSiteMessage(sample, CHAIN, 'eth_signTypedData_v4', [sample.safe, JSON.stringify(data)])
  expect(typed(mail).hash).toBe(hashTypedData(mail))
  expect(() => typed({ ...mail, domain: {} })).toThrow('requires a chainId')
  expect(() => typed({ ...mail, domain: { chainId: 1 } })).toThrow('for chain 1')
  expect(() => typed({ ...mail, domain: { chainId: String(CHAIN) } })).toThrow('signed domain')
  expect(() => typed({ ...mail, types: { ...mail.types, EIP712Domain: [] } })).toThrow('signed domain')
  for (const primaryType of ['SafeOp', 'SafeTx', 'SafeMessage']) {
    expect(() => typed({ ...mail, primaryType, types: { [primaryType]: mail.types.Mail } })).toThrow(primaryType)
  }
  expect(() => typed({ ...mail, domain: { chainId: CHAIN, verifyingContract: sample.safe } })).toThrow('connected account')
  expect(() => typed({ ...mail, domain: { chainId: CHAIN, verifyingContract: sample.owner } })).toThrow('user rejected')
})

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('pins each side-panel approval to the page, live Safe and reviewed device', async () => {
  const { proc, url } = await startFlatLocal()
  try {
    const local = await connectFlat(url)
    const session = flatManagerOps(wasm)
    const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
    const { db } = await freshDb()
    const env = { db, core: directCore() }
    const wallet = await setupFlat(env, manager, local)
    const { safe } = wallet
    let ask: FlatAsk | undefined
    // the connection's changes, which Connected sites and the site bar read again on (flat-sites.tsx)
    let changes = 0
    const site = flatDapps(env, local, wallet, request => { ask = request }, undefined, () => changes++)
    const send = (method: string, params: unknown[] = []) => site.answer(ORIGIN, 7, method, params)
    const sign = () => send('personal_sign', ['hello', safe])
    const messages = async () => (await all<StatelessRecord>(db, 'stateless')).filter(r => r.kind === 'message')
    expect(() => flatDapps(env, { ...local, chain: 1 }, wallet, () => {})).toThrow('local single-owner')
    expect(await send('eth_accounts')).toEqual([])
    await expect(sign()).rejects.toMatchObject({ code: 4100 })
    const join = send('eth_requestAccounts')
    const first = ask!
    expect(first.origin).toBe(ORIGIN)
    site.dropTab(7, 'navigated')
    await expect(join).rejects.toMatchObject({ code: 4900 })
    const again = send('eth_requestAccounts')
    await first.approve()
    expect(await send('eth_accounts')).toEqual([])
    await ask!.approve()
    expect(await again).toEqual([safe])
    expect(await site.answer(ORIGIN, 8, 'eth_accounts', [])).toEqual([])
    expect(await site.answer('https://other.example', 7, 'eth_accounts', [])).toEqual([])
    expect(site.connected(7, ORIGIN)).toBe(true)
    expect(site.connected(8, ORIGIN)).toBe(false)
    expect([site.connections(), changes]).toEqual([[{ tab: 7, origin: ORIGIN }], 1])
    site.disconnect(8, ORIGIN)
    site.disconnect(7, 'https://other.example')
    expect([site.connections(), changes]).toEqual([[{ tab: 7, origin: ORIGIN }], 1])
    expect(await send('eth_accounts')).toEqual([safe])
    const interrupted = sign()
    const oldReview = ask!
    site.disconnect(7, ORIGIN)
    expect([site.connected(7, ORIGIN), site.connections(), changes]).toEqual([false, [], 2])
    await expect(interrupted).rejects.toMatchObject({ code: 4900 })
    await oldReview.approve()
    expect(await messages()).toHaveLength(0)
    expect(await send('eth_accounts')).toEqual([])
    await expect(sign()).rejects.toMatchObject({ code: 4100 })
    const reconnect = send('eth_requestAccounts')
    await ask!.approve()
    expect(await reconnect).toEqual([safe])
    await expect(send('eth_sendTransaction')).rejects.toMatchObject({ code: -32602 })
    await expect(send('wallet_sendCalls', [{ calls: [] }])).rejects.toMatchObject({ code: 4200 })
    await expect(send('eth_sign', [safe, '0x00'])).rejects.toMatchObject({ code: 4200 })
    const no = sign()
    await expect(sign()).rejects.toMatchObject({ code: -32005 })
    ask!.reject()
    await expect(no).rejects.toMatchObject({ code: 4001 })
    expect(await messages()).toHaveLength(0)
    const yes = send('eth_signTypedData_v4', [safe, mail])
    const review = ask!
    expect(review.message?.hash).toBe(hashTypedData(mail))
    await Promise.all([review.approve(), review.approve()])
    const signature = await yes as Hex
    const valid = await local.client.readContract({
      address: safe, abi: parseAbi(['function isValidSignature(bytes32,bytes) view returns (bytes4)']),
      functionName: 'isValidSignature', args: [hashTypedData(mail), signature],
    })
    expect(valid).toBe('0x1626ba7e')
    expect(await messages()).toHaveLength(1)
    const stale = sign().catch(e => e)
    await replaceFlatDevice(env, manager, local, wallet)
    await expect(ask!.approve()).rejects.toThrow('registration changed')
    expect(await stale).toMatchObject({ code: 4900 })
    expect(await messages()).toHaveLength(1)
    expect(await send('eth_accounts')).toEqual([])
    site.close()
    await expect(send('eth_accounts')).rejects.toMatchObject({ code: 4900 })
  } finally {
    proc.kill()
  }
}, 90_000)
