// A site's transaction the member approves (lib/flat-dapps.ts): the ERC-20 tokens its receipt's logs
// move into or out of the Safe join the tokens Home reads (lib/held-tokens.ts, noteTokens); one the
// member rejects is never paid, and saves none. The wallet's reads, the review and the payment are
// stand-ins here.
import { IDBFactory } from 'fake-indexeddb'
import { type Address, type Hex, getAddress, pad, toEventSelector, toHex, zeroHash } from 'viem'
import { expect, it, vi } from 'vitest'
import { openDb } from '../src/lib/db'
import type { FlatAccount, Local } from '../src/lib/flat-owner'
import { seenTokens } from '../src/lib/held-tokens'

const pay = vi.hoisted(() => ({ paid: 0, logs: [] as unknown[] }))
vi.mock('../src/lib/sealed', async (real) => ({ ...(await real<object>()), assertUnlocked: () => {} }))
vi.mock('../src/lib/flat-owner', async (real) => ({
  ...(await real<object>()),
  requireNextPayment: async () => {},
  readFlat: async () => wallet,
  flatPayment: async () => {
    pay.paid++
    return { transactionHash: `0x${'ab'.repeat(32)}`, logs: pay.logs }
  },
}))
vi.mock('../src/lib/flat-transfer', async (real) => {
  const { safeTx } = await import('../src/lib/safe')
  return {
    ...(await real<object>()),
    reviewCall: async (_db: unknown, _local: unknown, current: FlatAccount, call: { to: Address; value: bigint; data: Hex }) => ({
      wallet: current, intent: { kind: 'call', nonce: current.nonce, ...call }, tx: safeTx({ ...call, nonce: current.nonce }),
      tree: undefined, quote: undefined, known: true, similar: [],
    }),
  }
})

const { flatDapps } = await import('../src/lib/flat-dapps')

const ORIGIN = 'http://localhost:5197'
const CHAIN = 31337
const ROUTER = getAddress('0x3bfa4769fb09eefc5a80d6e87c3b9c650f7ae48e')
const wallet: FlatAccount = {
  owner: getAddress('0x0000000000000000000000000000000000004321'),
  safe: getAddress('0x0000000000000000000000000000000000001234'),
  registration: zeroHash, balance: 10n ** 17n, nonce: 0n,
}
const AIRDROP = getAddress('0x00000000000000000000000000000000000a12d0')
const SPENT = getAddress('0x00000000000000000000000000000000000a5e47')
const ELSEWHERE = getAddress('0x00000000000000000000000000000000000e15e0')
const TRANSFER = toEventSelector('Transfer(address,address,uint256)')
const transfer = (token: Address, from: Address, to: Address) => ({ address: token, topics: [TRANSFER, pad(from), pad(to)], data: pad(toHex(5n)) })

it('an approved site transaction saves the ERC-20 tokens its receipt moved for the Safe; a rejected one saves none', async () => {
  const db = await openDb(new IDBFactory())
  let ask: { tx?: unknown; approve(): Promise<void>; reject(): void } | undefined
  const site = flatDapps({ db, core: {} as never }, { chain: CHAIN } as Local, wallet, (a) => { ask = a })
  const connect = site.answer(ORIGIN, 1, 'eth_requestAccounts', [])
  await ask!.approve()
  expect(await connect).toEqual([wallet.safe])
  pay.logs = [transfer(AIRDROP, ROUTER, wallet.safe), transfer(SPENT, wallet.safe, ROUTER), transfer(ELSEWHERE, ROUTER, ELSEWHERE)]
  const send = () => site.answer(ORIGIN, 1, 'eth_sendTransaction', [{ from: wallet.safe, to: ROUTER, value: '0x0', data: '0x04e45aaf' }])
  const reviewed = () => vi.waitFor(() => expect(ask?.tx && ask.tx !== 'checking').toBe(true))

  const no = send()
  await reviewed()
  ask!.reject()
  expect(await no.then(() => undefined, (e) => site.error(e))).toMatchObject({ code: 4001 })
  expect(pay.paid).toBe(0)
  expect(await seenTokens(db, CHAIN, wallet.safe)).toEqual([])

  const yes = send()
  await reviewed()
  await ask!.approve()
  expect(await yes).toBe(`0x${'ab'.repeat(32)}`)
  expect(pay.paid).toBe(1)
  const seen = await seenTokens(db, CHAIN, wallet.safe)
  expect(seen).toContain(AIRDROP)
  expect(seen).toContain(SPENT)
  expect(seen).not.toContain(ELSEWHERE)
})
