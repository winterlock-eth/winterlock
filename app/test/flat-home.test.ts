// The flat wallet's Home and Activity data on Anvil (lib/flat-home.ts): what the Safe holds, and its
// activity from the wallet's own payment records plus the transfers into the Safe. One ETH payment
// from the Safe; ETH and a token sent to it from an Anvil account; and a token payment as the
// wallet's records will hold one.

import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Address, type Hex, encodeFunctionData, getAddress, keccak256, parseEther, toHex } from 'viem'
import { expect, it } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { writeStrict } from '../src/lib/db'
import { flatRecords, readFlatActivity, readFlatHoldings, readFlatToken } from '../src/lib/flat-home'
import { connectFlat, flatPayment, setupFlat } from '../src/lib/flat-owner'
import { listedTokens, setFlatTokens } from '../src/lib/flat-tokens'
import { flatTxJson } from '../src/lib/flat-relay'
import { noteTokens } from '../src/lib/held-tokens'
import type { Core } from '../src/lib/keylog'
import { ERC20_ABI, safeTx } from '../src/lib/safe'
import { lock, unlock } from '../src/lib/vault'
import { TEST_PASSWORD, directCore, freshDb, wasm } from './flat-helpers'

/** A minimal ERC-20 token, TST with 6 decimals; its deployer holds 1,000,000 TST. Built with
 * `solc-0.8.28 --strict-assembly --evm-version paris --optimize --bin` from:
 *
 *   object "TestToken" {
 *     code {
 *       sstore(caller(), 1000000000000)
 *       datacopy(0, dataoffset("runtime"), datasize("runtime"))
 *       return(0, datasize("runtime"))
 *     }
 *     object "runtime" {
 *       code {
 *         switch shr(224, calldataload(0))
 *         case 0x70a08231 { mstore(0, sload(calldataload(4))) return(0, 32) }
 *         case 0x313ce567 { mstore(0, 6) return(0, 32) }
 *         case 0x95d89b41 { mstore(0, 32) mstore(32, 3) mstore(64, "TST") return(0, 96) }
 *         case 0xa9059cbb {
 *           let to := calldataload(4)
 *           let value := calldataload(36)
 *           let held := sload(caller())
 *           if lt(held, value) { revert(0, 0) }
 *           sstore(caller(), sub(held, value))
 *           sstore(to, add(sload(to), value))
 *           mstore(0, value)
 *           log3(0, 32, 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, caller(), to)
 *           mstore(0, 1)
 *           return(0, 32)
 *         }
 *         default { revert(0, 0) }
 *       }
 *     }
 *   }
 */
const TEST_TOKEN: Hex =
  '0x64e8d4a51000335560b68060146000396000f3fe60003560e01c806370a082311460a9578063313ce56714609e57806395d89b411460845763a9059cbb14603157600080fd5b6004356024353354818110607f578190033355808254018255600052337fddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef60206000a3600160005260206000f35b600080fd5b60206000526003602052621514d560ea1b60405260606000f35b600660005260206000f35b6004355460005260206000f3'

const RECIPIENT = getAddress('0x0000000000000000000000000000000000005678')

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('shows an ETH payment, a token payment and the transfers into the flat Safe', async () => {
  const { proc, url, client, account } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  try {
    const local = await connectFlat(url)
    const { safe, registration } = await setupFlat(env, manager, local)
    const send = async (to: Address | undefined, data: Hex, value = 0n) => {
      const receipt = await client.waitForTransactionReceipt({ hash: await client.sendTransaction({ chain: null, account, to, data, value }) })
      expect(receipt.status).toBe('success')
      return receipt
    }
    // 1 ETH into the Safe, then 2.5 TST, each from the Anvil account
    await send(safe, '0x', parseEther('1'))
    const token = getAddress((await send(undefined, TEST_TOKEN)).contractAddress!)
    const tokenIn = await send(token, encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [safe, 2_500_000n] }))
    // 0.1 ETH out of the Safe: the wallet's own payment, settled and recorded
    const paid = await flatPayment(env, local, safeTx({ to: RECIPIENT, nonce: 0n, value: parseEther('0.1') }))
    const [record] = await flatRecords(db, local.chain, safe)
    expect(record.summary).toMatchObject({ status: 'paid', transaction: paid.transactionHash })

    // Home: a token is read once the wallet knows it, never from the transfer alone
    const tst = { token, symbol: 'TST', decimals: 6, balance: 2_500_000n }
    expect(await readFlatHoldings(db, local, safe)).toEqual([])
    // a token the chain lists, as the send form offers it (flat-tokens.ts), is read on Home and in
    // Activity without being seen first; a listed address that doesn't answer as a token isn't shown
    const list = listedTokens(local.chain)
    setFlatTokens(local.chain, [{ address: token, symbol: 'TST', decimals: 6 }, { address: RECIPIENT, symbol: 'NONE', decimals: 6 }])
    try {
      expect(await readFlatHoldings(db, local, safe)).toEqual([tst])
      expect((await readFlatActivity(db, local, safe)).entries.map((e) => e.amount?.symbol)).toEqual(['ETH', 'TST', 'ETH'])
    } finally {
      setFlatTokens(local.chain, list)
    }
    expect(await readFlatHoldings(db, local, safe)).toEqual([])
    expect(await readFlatHoldings(db, local, safe, [token])).toEqual([tst])
    expect(await readFlatToken(local, safe, token)).toEqual({ symbol: 'TST', decimals: 6, balance: 2_500_000n })
    expect(await readFlatToken(local, safe, RECIPIENT)).toBeNull()

    // Activity: the payment, then the transfers in, newest first
    const activity = await readFlatActivity(db, local, safe, { listed: [token] })
    expect(activity.complete).toBe(true)
    expect(activity.entries.map((e) => [e.kind, e.amount?.symbol, e.amount?.value, e.party, e.ok])).toEqual([
      ['sent', 'ETH', parseEther('0.1'), RECIPIENT, true],
      ['received', 'TST', 2_500_000n, account, true],
      ['received', 'ETH', parseEther('1'), account, true],
    ])
    expect(activity.entries[0]).toMatchObject({ id: record.summary.hash, hash: paid.transactionHash, explorer: null })
    expect(activity.entries[1]).toMatchObject({ hash: tokenIn.transactionHash, amount: { token, decimals: 6 } })
    const at = Number((await client.getBlock({ blockNumber: paid.blockNumber })).timestamp) * 1000
    expect(activity.entries[0].at).toBe(at)
    expect(activity.unread).toBeUndefined()
    // a payment whose receipt can't be read isn't left out in silence: the read says why
    const cut = { ...local, client: { ...local.client, getTransactionReceipt: async () => { throw new Error('HTTP request failed.') } } }
    const gap = await readFlatActivity(db, cut as never, safe, { listed: [token] })
    expect(gap.entries.map((e) => e.kind)).toEqual(['received', 'received'])
    expect(gap.unread).toEqual(new Error('HTTP request failed.'))
    // without the token listed, its transfer in isn't read
    expect((await readFlatActivity(db, local, safe)).entries.map((e) => e.amount?.symbol)).toEqual(['ETH', 'ETH'])
    // the transfers in are read over the last blocks only; the wallet's records stay
    const recent = await readFlatActivity(db, local, safe, { listed: [token], blocks: 1n })
    expect(recent).toMatchObject({ complete: false, blocks: 1n })
    expect(recent.entries.map((e) => e.kind)).toEqual(['sent'])

    // A token payment as the wallet records one: its token is read on Home and named in Activity
    const hash = keccak256(toHex('a token payment')) as Hex
    const data = encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [RECIPIENT, 1_000_000n] })
    await writeStrict(db, 'settings', [{
      key: `flat-outcome.v1:${local.chain}:${safe}:${hash}:${registration}`,
      value: {
        saved: { hash, safe, chain: local.chain, registration, safeTx: flatTxJson(safeTx({ to: token, data, nonce: 1n })) },
        summary: { status: 'paid', hash, safe, nonce: '1', transaction: tokenIn.transactionHash, refund: '0' },
      },
    }])
    expect(await readFlatHoldings(db, local, safe)).toEqual([tst])
    const both = await readFlatActivity(db, local, safe)
    expect(both.entries.find((e) => e.id === hash)).toMatchObject({ kind: 'sent', party: RECIPIENT, ok: true, amount: { token, symbol: 'TST', decimals: 6, value: 1_000_000n } })
    expect(both.entries.filter((e) => e.kind === 'sent').map((e) => e.amount?.symbol).sort()).toEqual(['ETH', 'TST'])
    expect(both.entries.filter((e) => e.kind === 'received').map((e) => e.amount?.symbol)).toEqual(['TST', 'ETH'])

    // A failed call still pays the relayer's refund (Safe 1.4.1 ExecutionFailure), in ETH or a token
    const failedEth = keccak256(toHex('a failed call')) as Hex
    const failedToken = keccak256(toHex('a failed call with token fee')) as Hex
    const feeUnread = keccak256(toHex('a failed call with a fee in no token we can read')) as Hex
    await writeStrict(db, 'settings', [
      {
        key: `flat-outcome.v1:${local.chain}:${safe}:${failedEth}:${registration}`,
        value: {
          saved: { hash: failedEth, safe, chain: local.chain, registration, safeTx: flatTxJson(safeTx({ to: RECIPIENT, data: '0x12345678', nonce: 2n, gasPrice: 1n })) },
          summary: { status: 'failed', hash: failedEth, safe, nonce: '2', transaction: paid.transactionHash, refund: '31000000000000' },
        },
      },
      {
        key: `flat-outcome.v1:${local.chain}:${safe}:${failedToken}:${registration}`,
        value: {
          saved: { hash: failedToken, safe, chain: local.chain, registration, safeTx: flatTxJson(safeTx({ to: RECIPIENT, data: '0x12345678', nonce: 3n, gasPrice: 1n, gasToken: token })) },
          summary: { status: 'failed', hash: failedToken, safe, nonce: '3', transaction: paid.transactionHash, refund: '500000' },
        },
      },
      {
        key: `flat-outcome.v1:${local.chain}:${safe}:${feeUnread}:${registration}`,
        value: {
          saved: { hash: feeUnread, safe, chain: local.chain, registration, safeTx: flatTxJson(safeTx({ to: RECIPIENT, data: '0x12345678', nonce: 4n, gasPrice: 1n, gasToken: RECIPIENT })) },
          summary: { status: 'failed', hash: feeUnread, safe, nonce: '4', transaction: paid.transactionHash, refund: '500000' },
        },
      },
    ])
    const withFailed = await readFlatActivity(db, local, safe)
    expect(withFailed.entries.find((e) => e.id === failedEth)).toMatchObject({
      kind: 'call', party: RECIPIENT, ok: false,
      moved: [{ value: 31_000_000_000_000n, decimals: 18, symbol: 'ETH', token: null, way: 'out', fee: true }],
    })
    expect(withFailed.entries.find((e) => e.id === failedToken)).toMatchObject({
      kind: 'call', party: RECIPIENT, ok: false,
      moved: [{ value: 500_000n, decimals: 6, symbol: 'TST', token, way: 'out', fee: true }],
    })
    const unreadFee = withFailed.entries.find((e) => e.id === feeUnread)
    expect(unreadFee).toMatchObject({ kind: 'call', ok: false, feeUnread: true })
    expect(unreadFee?.moved).toBeUndefined()

    // a token the Safe was seen with (held-tokens.ts) is read too
    await noteTokens(db, local.chain, safe, [token])
    expect(await readFlatHoldings(db, local, safe)).toEqual([tst])

    // locked, the records stay sealed: only what the chain shows is read
    await lock(db)
    expect(await flatRecords(db, local.chain, safe)).toEqual([])
    expect((await readFlatActivity(db, local, safe, { listed: [token] })).entries.map((e) => e.kind)).toEqual(['received', 'received'])
    await unlock(db, TEST_PASSWORD)
  } finally {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    proc.kill()
  }
}, 120_000)
