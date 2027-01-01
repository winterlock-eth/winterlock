// The calldata of the exit tool is what the app's own encoder writes (viem, with the app's ABIs):
// every part at the next free place, padded to whole words, nothing after it.
//   - The calls of ../calldata.json, which Foundry's cast encoded (calldata-fixtures.sh). The
//     crate's tests compare the tool's encoder with the same file (src/abi.rs).
//   - Transactions that the tool wrote with --out: the samples of a local run in ../samples, and
//     with EXIT_CHECK_SENT every transaction that check.sh sent. Each is taken apart and encoded
//     again, and must come out the same.
// Run by the app's vitest: from app/, `vitest run --dir ../exit/check calldata`.
import { readFileSync, readdirSync } from 'node:fs'
import { type Address, type Hex, decodeFunctionData, encodeFunctionData, getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { OWNER_ABI } from '../../../app/src/lib/flat-owner'
import { SAFE_ABI, execCalldata } from '../../../app/src/lib/safe'

// The wallet's pins of Safe's local build: nothing here reads them.
vi.hoisted(() => vi.stubGlobal('__LOCAL_SAFE_PINS__', null))

const fixture = JSON.parse(readFileSync(new URL('../calldata.json', import.meta.url), 'utf8'))

describe('the calls that cast encoded', () => {
  it.each(fixture.execTransaction as any[])('execTransaction: $name', call => {
    const tx = {
      to: call.to as Address, value: BigInt(call.value), data: call.data as Hex, operation: call.operation,
      safeTxGas: BigInt(call.safeTxGas), baseGas: BigInt(call.baseGas), gasPrice: BigInt(call.gasPrice),
      gasToken: call.gasToken as Address, refundReceiver: call.refundReceiver as Address, nonce: 0n,
    }
    expect(execCalldata(tx, call.signatures)).toBe(call.calldata)
  })

  it.each(fixture.edit as any[])('edit: $name', call => {
    const key = { ...call.key, start: BigInt(call.key.start) }
    const made = encodeFunctionData({
      abi: OWNER_ABI, functionName: 'edit',
      args: [BigInt(call.signer), BigInt(call.target), key, { deadline: BigInt(call.deadline), proof: call.proof }, call.possession, BigInt(call.survivor)],
    })
    expect(made).toBe(call.calldata)
  })
})

/** The files of `--out` in a folder. */
function written(folder: URL | string) {
  const at = typeof folder === 'string' ? folder : folder.pathname
  return readdirSync(at).filter(name => name.endsWith('.json')).sort().map(name => ({ name, text: readFileSync(`${at}/${name}`, 'utf8') }))
}

/** One transaction of the tool: the shape of its file, and its calldata encoded again. */
function check(text: string) {
  // One line: the chain id as a number, then to, value and data as text.
  expect(text).toMatch(/^\{"chainId": [1-9][0-9]*, "to": "0x[0-9a-fA-F]{40}", "value": "0", "data": "0x(?:[0-9a-f]{2})+"\}\n$/)
  const tx = JSON.parse(text) as { chainId: number; to: Address; value: string; data: Hex }
  expect(Object.keys(tx)).toEqual(['chainId', 'to', 'value', 'data'])
  expect(getAddress(tx.to)).toBe(tx.to)
  // execTransaction on a Safe, or edit on a member: the tool writes nothing else.
  if (tx.data.startsWith('0x6a761202')) {
    const call = decodeFunctionData({ abi: SAFE_ABI, data: tx.data })
    expect(call.functionName).toBe('execTransaction')
    expect(encodeFunctionData({ abi: SAFE_ABI, functionName: 'execTransaction', args: call.args as never })).toBe(tx.data)
    return 'execTransaction'
  }
  const call = decodeFunctionData({ abi: OWNER_ABI, data: tx.data })
  expect(call.functionName).toBe('edit')
  expect(encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: call.args as never })).toBe(tx.data)
  return 'edit'
}

describe('transactions that the tool wrote', () => {
  it('the samples of a local run', () => {
    const samples = written(new URL('../samples/', import.meta.url))
    expect(samples.map(s => [s.name, check(s.text)])).toEqual([['register.json', 'edit'], ['swap-owner.json', 'execTransaction']])
  })

  const sent = process.env.EXIT_CHECK_SENT
  it.skipIf(!sent)('every transaction that check.sh sent', () => {
    const files = written(sent!)
    const kinds = files.map(file => check(file.text))
    expect(kinds.length).toBeGreaterThan(10)
    expect(new Set(kinds)).toEqual(new Set(['execTransaction', 'edit']))
  })
})
