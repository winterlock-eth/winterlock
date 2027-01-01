// The sending page (send/send.js, a page of the site) against the wallet it serves. The page is a
// classic script with no build and no library: what it knows of the contracts is written into it.
// Here those facts are held against the wallet's own (the pinned contracts, the ABIs, the
// encoders), and the page's test data (send/fixtures.json) against what the wallet's encoders
// give, so the page's own tests (send/send.test.mjs) read real transactions. And the link and the
// text the wallet hands out (lib/own-send.ts) are what the page reads.
//
// After a change of the cases below: SEND_FIXTURES=write npx vitest run test/send-page.test.ts

import { readFileSync, writeFileSync } from 'node:fs'
import { type Address, type Hex, encodeFunctionData, getAddress, keccak256, parseAbi, toFunctionSelector, zeroAddress, zeroHash } from 'viem'
import { describe, expect, it } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { PROXY_CODE_HASHES, SINGLETONS } from '../../exposure/src/lib/known'
import { OWNER_ABI } from '../src/lib/flat-owner'
import { callJson, sendPageLink } from '../src/lib/own-send'
import { MULTISEND, SAFE_ABI, batchTx, cancelTx, execCalldata, multiSendData, safeTx } from '../src/lib/safe'
import { SAFE_141, SAFE_141_CODE } from '../src/lib/solo'
import { sendPage as page } from './send-page-script'

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const MEMBER = getAddress('0x3e3be50000000000000000000000000000000001')
const OTHER_MEMBER = getAddress('0x3e3be50000000000000000000000000000000002')
const TO = getAddress('0x2222222222222222222222222222222222222222')
const RECEIVER = getAddress('0xfee0000000000000000000000000000000000003')
const USDC = getAddress('0x036cbd53842c5426634e7929541ec2318f3dcf7e')
const NEW_OWNER = getAddress('0x4e40000000000000000000000000000000000004')
const PREVIOUS = getAddress('0x0000000000000000000000000000000000000001')
const OTHER = getAddress('0x0dd0000000000000000000000000000000000005')
/** Stand-ins for a signer's proof: the page reads none of it. */
const SIGNATURES = `0x${'5a'.repeat(137)}` as Hex
const PROOF = `0x${'11'.repeat(70)}` as Hex
const POSSESSION = `0x${'22'.repeat(33)}` as Hex
const DEADLINE = 1_800_000_000n
const ERC20 = parseAbi(['function transfer(address to, uint256 amount) returns (bool)'])
const OWNERS = parseAbi([
  'function swapOwner(address prevOwner, address oldOwner, address newOwner)',
  'function addOwnerWithThreshold(address owner, uint256 _threshold)',
  'function removeOwner(address prevOwner, address owner, uint256 _threshold)',
  'function changeThreshold(uint256 _threshold)',
])
const transfer = encodeFunctionData({ abi: ERC20, functionName: 'transfer', args: [TO, 1_000000n] })
const key = { profile: manifest.profiles.leanSphincsF.id as Hex, material: `0x${'77'.repeat(32)}` as Hex, scope: SAFE, start: 0n, height: 0, rights: 1 }
const blank = { profile: zeroHash, material: zeroHash, scope: zeroAddress, start: 0n, height: 0, rights: 0 }
const row = (group: bigint, at: bigint) => (group << 64n) | at
const edit = (target: bigint, next: typeof key, possession: Hex, deadline = DEADLINE) =>
  encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, target, next, { deadline, proof: PROOF }, possession, 0n] })
const retire = (group: bigint, deadline = DEADLINE) => encodeFunctionData({ abi: OWNER_ABI, functionName: 'retireGroup', args: [0n, group, { deadline, proof: PROOF }, 0n] })
const exec = (fields: Parameters<typeof safeTx>[0]) => execCalldata(safeTx(fields), SIGNATURES)
const onSafe = (data: Hex) => exec({ to: SAFE, nonce: 4n, data })

/** The page's test data: each a call as the wallet's own encoders write it. */
const cases: Record<string, { to: Address; data: Hex }> = {
  payOwn: { to: SAFE, data: exec({ to: TO, nonce: 4n, value: 10n ** 14n }) },
  payRelayed: { to: SAFE, data: exec({ to: TO, nonce: 4n, value: 10n ** 14n, safeTxGas: 60_000n, baseGas: 40_000n, gasPrice: 1n, refundReceiver: RECEIVER }) },
  cancel: { to: SAFE, data: execCalldata(cancelTx(SAFE, 4n), SIGNATURES) },
  token: { to: SAFE, data: exec({ to: USDC, nonce: 4n, data: transfer }) },
  call: { to: SAFE, data: exec({ to: OTHER, nonce: 4n, value: 5n, data: '0xdeadbeef01' }) },
  delegate: { to: SAFE, data: exec({ to: OTHER, nonce: 4n, data: '0xdeadbeef', operation: 1 }) },
  safeBatch: { to: SAFE, data: execCalldata(batchTx([{ to: TO, value: 10n ** 14n, data: '0x' }, { to: USDC, value: 0n, data: transfer }], 4n), SIGNATURES) },
  swapOwner: { to: SAFE, data: onSafe(encodeFunctionData({ abi: OWNERS, functionName: 'swapOwner', args: [PREVIOUS, MEMBER, NEW_OWNER] })) },
  addOwner: { to: SAFE, data: onSafe(encodeFunctionData({ abi: OWNERS, functionName: 'addOwnerWithThreshold', args: [NEW_OWNER, 2n] })) },
  removeOwner: { to: SAFE, data: onSafe(encodeFunctionData({ abi: OWNERS, functionName: 'removeOwner', args: [PREVIOUS, MEMBER, 1n] })) },
  changeThreshold: { to: SAFE, data: onSafe(encodeFunctionData({ abi: OWNERS, functionName: 'changeThreshold', args: [2n] })) },
  safeItself: { to: SAFE, data: onSafe('0xe19a9dd9000000000000000000000000000000000000000000000000000000000000dead') },
  editAdd: { to: MEMBER, data: edit(row(1n, 2n), key, POSSESSION) },
  editRemove: { to: MEMBER, data: edit(row(1n, 2n), blank, '0x') },
  retireGroup: { to: MEMBER, data: retire(2n) },
  batch: { to: MULTISEND.address, data: multiSendData([{ to: MEMBER, value: 0n, data: edit(row(1n, 0n), key, POSSESSION) }, { to: MEMBER, value: 0n, data: retire(2n, DEADLINE - 600n) }]) },
  batchTwoMembers: { to: MULTISEND.address, data: multiSendData([{ to: MEMBER, value: 0n, data: retire(2n) }, { to: OTHER_MEMBER, value: 0n, data: retire(3n) }]) },
  batchWithValue: { to: MULTISEND.address, data: multiSendData([{ to: MEMBER, value: 1n, data: retire(2n) }]) },
  batchOfOther: { to: MULTISEND.address, data: multiSendData([{ to: USDC, value: 0n, data: transfer }]) },
}
const file = new URL('../../send/fixtures.json', import.meta.url)
const written = `${JSON.stringify({ about: 'Calls as the wallet’s encoders write them, made and checked by app/test/send-page.test.ts.', chain: 84532, cases }, null, 1)}\n`

describe('the sending page’s test data', () => {
  it('is what the wallet’s own encoders give', () => {
    if (process.env.SEND_FIXTURES === 'write') writeFileSync(file, written)
    expect(readFileSync(file, 'utf8')).toBe(written)
  })
})

describe('what the sending page knows of the contracts', () => {
  it('the functions it reads, by the ABIs the wallet calls them with', () => {
    const selector = (abi: readonly unknown[], name: string) => toFunctionSelector((abi as { type: string; name?: string }[]).find((f) => f.type === 'function' && f.name === name) as never)
    expect(page.SELECTORS).toEqual({
      exec: selector(SAFE_ABI, 'execTransaction'),
      batch: multiSendData([]).slice(0, 10),
      edit: selector(OWNER_ABI, 'edit'),
      retireGroup: selector(OWNER_ABI, 'retireGroup'),
      swapOwner: selector(OWNERS, 'swapOwner'),
      addOwner: selector(OWNERS, 'addOwnerWithThreshold'),
      removeOwner: selector(OWNERS, 'removeOwner'),
      changeThreshold: selector(OWNERS, 'changeThreshold'),
      transfer: selector(ERC20, 'transfer'),
    })
  })

  it('a Safe: the proxies and the code of Safe’s releases 1.3.0 to 1.5.0, as the exposure check pins them; the wallet’s own among them', () => {
    const served = ['1.3.0', '1.4.1', '1.5.0']
    // each proxy's code, by its hash
    expect(Object.fromEntries(Object.entries(page.SAFE_PROXIES).map(([code, version]) => [keccak256(code as Hex), version])))
      .toEqual(Object.fromEntries(Object.entries(PROXY_CODE_HASHES).filter(([, version]) => served.includes(version))))
    expect(page.SAFE_SINGLETONS).toEqual(Object.fromEntries(SINGLETONS.filter((s) => served.includes(s.version)).map((s) => [s.address.toLowerCase(), s.version])))
    const own = Object.entries(page.SAFE_PROXIES).find(([, version]) => version === '1.4.1')![0] as Hex
    expect(keccak256(own)).toBe(SAFE_141_CODE.SafeProxy)
    const slot0 = `0x${SAFE_141.singletonL2.slice(2).toLowerCase().padStart(64, '0')}`
    expect(page.checkTarget({ address: SAFE.toLowerCase(), is: 'safe' }, own, slot0)).toContain('is a Safe, version 1.4.1')
  })

  it('a signer contract: the pinned member’s code before its first key; the batch contract’s address', () => {
    expect(page.SIGNER_PREFIX).toBe(manifest.member.runtimePrefix)
    const code = `${manifest.member.runtimePrefix}${manifest.member.example.material.slice(2)}`
    expect(keccak256(code as Hex)).toBe(manifest.member.example.runtimeKeccak256)
    expect(page.checkTarget({ address: manifest.member.example.address.toLowerCase(), is: 'signer' }, code)).toContain('is a Winterlock signer contract')
    expect(page.BATCHER).toBe(MULTISEND.address.toLowerCase())
  })
})

describe('what the wallet hands out is what the page reads', () => {
  const call = { chain: 84532, to: SAFE, data: cases.payRelayed.data }
  const read = { chain: 84532, to: SAFE.toLowerCase(), data: call.data }

  it('the link to the page, from a folder of the site or under a gateway’s path', () => {
    for (const at of ['https://winterlock.eth.limo/send/', 'https://gateway.example/ipfs/bafybeigdyrzt5sfp7udm7hu76uh7y26nf3efuylqabf3oclgtqy55fbzdi/send/', 'http://127.0.0.1:4173/send/index.html'])
      expect({ ...page.parseInput(sendPageLink(at, call)) }).toEqual(read)
    // as the page reads it from its own address: the fragment alone
    expect({ ...page.parseInput(new URL(sendPageLink('https://winterlock.eth.limo/send/', call)).hash) }).toEqual(read)
  })

  it('“Copy all as text”', () => {
    expect({ ...page.parseInput(callJson(call)) }).toEqual(read)
    expect(JSON.parse(callJson(call))).toEqual({ chainId: 84532, to: SAFE, value: '0', data: call.data })
  })

  it('and every call of the test data is one the page reads or refuses by its rules', () => {
    const refused = ['batchWithValue', 'batchOfOther']
    for (const [name, c] of Object.entries(cases)) {
      const run = () => page.describe(page.parseInput(callJson({ chain: 84532, ...c })))
      if (refused.includes(name)) expect(run, name).toThrow(/This batch has a part this page doesn’t send/)
      else expect(run().target, name).toBe(c.to.toLowerCase())
    }
  })
})
