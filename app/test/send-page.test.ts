// The sending page (send/send.js, a page of the site) against the wallet it serves. The page is a
// classic script with no build and no library: what it knows of the contracts is written into it.
// Here those facts are held against the wallet's own (the pinned contracts, the ABIs, the
// encoders), and the page's test data (send/fixtures.json) against what the wallet's encoders
// give, so the page's own tests (send/send.test.mjs) read real transactions. And the link and the
// text the wallet hands out (lib/own-send.ts) are what the page reads.
//
// After a change of the cases below: SEND_FIXTURES=write npx vitest run test/send-page.test.ts

import { readFileSync, writeFileSync } from 'node:fs'
import { type Address, type Hex, encodeFunctionData, getAddress, keccak256, parseAbi, toEventSelector, toFunctionSelector, zeroAddress, zeroHash } from 'viem'
import { describe, expect, it } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { PROXY_CODE_HASHES, SINGLETONS } from '../../exposure/src/lib/known'
import { chainById } from '../src/lib/chains'
import { FLAT_TESTNETS } from '../src/lib/flat-networks'
import { DEVICE, OWNER_ABI, RIGHTS, TEAM_RIGHTS } from '../src/lib/flat-owner'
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
/** The signer contract's rights, as it numbers them (contracts/src/flat/FlatOwner.sol; held against the source below). */
const MANAGE = 1
const TX = 8
const RECOVER = 32
/** A device's payment key as the wallet registers it (lib/flat-owner.ts, deviceGrant): for its Safe,
 * to approve its transactions and sign its messages. */
const key = { profile: manifest.profiles.leanSphincsF.id as Hex, material: `0x${'77'.repeat(32)}` as Hex, scope: SAFE, start: 0n, height: 0, rights: RIGHTS }
/** A manager key and a recovery key: for no one Safe, as the contract demands (FlatOwner._valid). */
const managerKey = { ...key, material: `0x${'88'.repeat(32)}` as Hex, scope: zeroAddress, rights: MANAGE }
const recoverKey = { ...key, material: `0x${'99'.repeat(32)}` as Hex, scope: zeroAddress, rights: RECOVER }
/** A device's set of one-time keys, as the wallet registers it: the one-time kind, four keys, for
 * its Safe, to approve its transactions; it comes with no proof of its own. */
const oneTimeKey = { profile: manifest.profiles.d6.id as Hex, material: `0x${'66'.repeat(32)}` as Hex, scope: SAFE, start: 4n, height: 2, rights: TX }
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
  // a fee with a price and no gas amounts, to whoever sends; a fee in a token, with and without gas amounts
  payFeeOpen: { to: SAFE, data: exec({ to: TO, nonce: 4n, value: 10n ** 14n, gasPrice: 2_000_000_000n }) },
  payFeeToken: { to: SAFE, data: exec({ to: TO, nonce: 4n, value: 10n ** 14n, safeTxGas: 60_000n, baseGas: 40_000n, gasPrice: 3n, gasToken: USDC, refundReceiver: RECEIVER }) },
  payFeeTokenOpen: { to: SAFE, data: exec({ to: TO, nonce: 4n, value: 10n ** 14n, gasPrice: 3n, gasToken: USDC, refundReceiver: RECEIVER }) },
  cancel: { to: SAFE, data: execCalldata(cancelTx(SAFE, 4n), SIGNATURES) },
  token: { to: SAFE, data: exec({ to: USDC, nonce: 4n, data: transfer }) },
  call: { to: SAFE, data: exec({ to: OTHER, nonce: 4n, value: 5n, data: '0xdeadbeef01' }) },
  delegate: { to: SAFE, data: exec({ to: OTHER, nonce: 4n, data: '0xdeadbeef', operation: 1 }) },
  safeBatch: { to: SAFE, data: execCalldata(batchTx([{ to: TO, value: 10n ** 14n, data: '0x' }, { to: USDC, value: 0n, data: transfer }], 4n), SIGNATURES) },
  safeBatchWithSelf: { to: SAFE, data: execCalldata(batchTx([{ to: SAFE, value: 0n, data: '0x' }, { to: TO, value: 10n ** 14n, data: '0x' }], 4n), SIGNATURES) },
  selfWithEth: { to: SAFE, data: exec({ to: SAFE, nonce: 4n, value: 10n ** 14n }) },
  // a batch signed with a fee in ETH: what it sends to others counts against the Safe's balance, what it sends to itself doesn't
  safeBatchFee: { to: SAFE, data: execCalldata({ ...batchTx([{ to: TO, value: 10n ** 14n, data: '0x' }, { to: SAFE, value: 5n, data: '0x' }, { to: USDC, value: 0n, data: transfer }], 4n), baseGas: 40_000n, gasPrice: 1n, refundReceiver: RECEIVER }, SIGNATURES) },
  swapOwner: { to: SAFE, data: onSafe(encodeFunctionData({ abi: OWNERS, functionName: 'swapOwner', args: [PREVIOUS, MEMBER, NEW_OWNER] })) },
  addOwner: { to: SAFE, data: onSafe(encodeFunctionData({ abi: OWNERS, functionName: 'addOwnerWithThreshold', args: [NEW_OWNER, 2n] })) },
  removeOwner: { to: SAFE, data: onSafe(encodeFunctionData({ abi: OWNERS, functionName: 'removeOwner', args: [PREVIOUS, MEMBER, 1n] })) },
  changeThreshold: { to: SAFE, data: onSafe(encodeFunctionData({ abi: OWNERS, functionName: 'changeThreshold', args: [2n] })) },
  safeItself: { to: SAFE, data: onSafe('0xe19a9dd9000000000000000000000000000000000000000000000000000000000000dead') },
  editAdd: { to: MEMBER, data: edit(DEVICE, key, POSSESSION) },
  editManager: { to: MEMBER, data: edit(row(0n, 1n), managerKey, POSSESSION) },
  editRecover: { to: MEMBER, data: edit(row(0n, 2n), recoverKey, POSSESSION) },
  editOneTime: { to: MEMBER, data: edit(DEVICE + 1n, oneTimeKey, '0x') },
  editRemove: { to: MEMBER, data: edit(row(1n, 2n), blank, '0x') },
  retireGroup: { to: MEMBER, data: retire(2n) },
  batch: { to: MULTISEND.address, data: multiSendData([{ to: MEMBER, value: 0n, data: edit(DEVICE, key, POSSESSION) }, { to: MEMBER, value: 0n, data: retire(2n, DEADLINE - 600n) }]) },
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

  it('what a Safe writes in the receipt when it has run a transaction, by the wallet’s ABI', () => {
    const topic = (name: string) => toEventSelector((SAFE_ABI as readonly { type: string; name?: string }[]).find((e) => e.type === 'event' && e.name === name) as never)
    expect(page.SAFE_EVENTS).toEqual({ success: topic('ExecutionSuccess'), failure: topic('ExecutionFailure') })
    expect(page.SAFE_EVENTS.success).not.toBe(page.SAFE_EVENTS.failure)
  })

  it('a key’s rights, as the signer contract’s source numbers them; the wallet’s own payment keys among them', () => {
    const source = readFileSync(new URL('../../contracts/src/flat/FlatOwner.sol', import.meta.url), 'utf8')
    const numbered = Object.fromEntries([...source.matchAll(/^ {4}uint8 public constant ([A-Z]+) = (\d+);$/gm)].map((m) => [m[1], Number(m[2])]))
    expect(page.RIGHTS).toEqual(numbered)
    expect(page.RIGHTS).toEqual({ MANAGE, ROTATE: 2, ISSUE: 4, TX, MESSAGE: 16, RECOVER })
    expect([RIGHTS, TEAM_RIGHTS]).toEqual([page.RIGHTS.TX | page.RIGHTS.MESSAGE, page.RIGHTS.TX])
    // a device's first payment key is in the first row of group 1
    expect(DEVICE).toBe(row(1n, 0n))
  })

  it('the networks: the wallet’s test networks, in its order and by its names, and no other', () => {
    expect(page.NETWORKS.map(([id]) => id)).toEqual([...FLAT_TESTNETS])
    for (const [id, name] of page.NETWORKS) expect(name).toBe(chainById(id)?.name)
    for (const chain of [1, 8453, 42161, 10, 100])
      expect(() => page.parseInput(callJson({ chain, ...cases.payOwn })), String(chain)).toThrow(/For now this page sends only on the test networks Base Sepolia, Arbitrum Sepolia and Sepolia\.$/)
  })

  it('a Safe: the proxies and the code of Safe’s releases 1.4.1 and 1.5.0, each as Safe and as SafeL2, as the exposure check pins them; the wallet’s own among them', () => {
    const served = ['1.4.1', '1.5.0']
    // each proxy's code, by its hash
    expect(Object.fromEntries(Object.entries(page.SAFE_PROXIES).map(([code, version]) => [keccak256(code as Hex), version])))
      .toEqual(Object.fromEntries(Object.entries(PROXY_CODE_HASHES).filter(([, version]) => served.includes(version))))
    const pinned = SINGLETONS.filter((s) => served.includes(s.version))
    expect(page.SAFE_SINGLETONS).toEqual(Object.fromEntries(pinned.map((s) => [s.address.toLowerCase(), s.version])))
    // both variants of both releases, and nothing earlier
    expect(pinned.map((s) => `${s.version} ${s.l2 ? 'SafeL2' : 'Safe'}`).sort()).toEqual(['1.4.1 Safe', '1.4.1 SafeL2', '1.5.0 Safe', '1.5.0 SafeL2'])
    expect(Object.values(page.SAFE_PROXIES).sort()).toEqual(served)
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
