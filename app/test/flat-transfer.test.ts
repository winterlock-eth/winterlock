import { type Address, getAddress, parseEther, zeroAddress, zeroHash } from 'viem'
import { afterEach, expect, it, vi } from 'vitest'
import { putSetting } from '../src/lib/db'
import type { FlatAccount, Local } from '../src/lib/flat-owner'
import { checkTransferTarget, reviewTransfer, transferIntent } from '../src/lib/flat-transfer'
import { putBookEntry, recordRecipient } from '../src/lib/recipient-book'
import { safeTx } from '../src/lib/safe'
import { freshDb } from './flat-helpers'

const wallet: FlatAccount = {
  owner: getAddress('0x' + '66'.repeat(20)), safe: getAddress('0x' + '77'.repeat(20)),
  balance: parseEther('1'), nonce: 12n, registration: zeroHash,
}
const to = getAddress('0x' + 'ab'.repeat(20))

afterEach(() => vi.unstubAllEnvs())

it('only builds a positive, exact ETH transfer at the displayed Safe nonce', () => {
  for (const bad of [wallet.safe, wallet.owner, zeroAddress, 'foo', to.slice(0, -1), '0xAb' + 'ab'.repeat(19)])
    expect(() => transferIntent(wallet, bad, '1')).toThrow()
  for (const bad of ['0', '1,0', '1e-1', 'Infinity', '-1', '+0.1', '1.000000000000000001', '0.0000000000000000001'])
    expect(() => transferIntent(wallet, to, bad)).toThrow()
  expect(transferIntent(wallet, to, '0.000000000000000001').tx).toEqual(safeTx({ to, nonce: 12n, value: 1n }))
  expect(transferIntent(wallet, to, '1').tx.value).toBe(wallet.balance)
  expect(() => transferIntent({ ...wallet, cosigner: to }, to, '1')).toThrow('single-owner')
  expect(() => transferIntent({ ...wallet, held: { hash: zeroHash, to, value: 1n, total: 0n, receiver: zeroAddress } }, to, '1')).toThrow('held')
})

it('preserves the reviewed one-time key for its two payment nonces', () => {
  const tree = { stamp: zeroHash, material: zeroHash, device: zeroHash, start: 12 }
  const at = (nonce: bigint) => transferIntent({ ...wallet, nonce, tree }, to, '1')
  expect(() => at(11n)).toThrow('starts after')
  expect(at(12n).tree).toEqual(tree)
  expect(at(13n).tree).toEqual(tree)
  expect(at(14n).tree).toBeUndefined()
})

it('checks current recipient code, warning lists, local address book and sent history', async () => {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { db } = await freshDb()
  const code = vi.fn().mockResolvedValue(undefined)
  const local = { client: { getCode: code }, chain: 31337 } as unknown as Local
  const nearby = (last: string): Address => getAddress(to.slice(0, -1) + last)
  const review = () => reviewTransfer(db, local, wallet, to, '0.1')
  try {
    expect(await review()).toMatchObject({ known: false, similar: [] })
    await putBookEntry(db, nearby('1'), 'test')
    await recordRecipient(db, local.chain, wallet.safe, nearby('2'))
    expect((await review()).similar).toEqual([nearby('1'), nearby('2')])
    await recordRecipient(db, local.chain, wallet.safe, to)
    expect(await review()).toMatchObject({ known: true, similar: [] })
    code.mockResolvedValueOnce('0x00')
    await expect(review()).rejects.toThrow('without code')
    await putSetting(db, 'warnlist:updated', [{ name: 'Local', date: '2026-03-01', domains: [], addresses: [to] }])
    await expect(review()).rejects.toThrow('warning list')
    await expect(checkTransferTarget(db, local, wallet, nearby('3'), to)).rejects.toThrow('warning list')
  } finally {
    db.close()
  }
})
