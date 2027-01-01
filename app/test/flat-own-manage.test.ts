// Management calls from the person's own account (src/lib/own-manage.ts), on a local chain: the
// wallet's own flows sign as usual and hand the call out in place of sending it; an ordinary
// account sends it; the flow, run again, finds it on the chain. A new device, its removal, and a
// change of recovery words. (The removal of a device with more keys than one round takes:
// flat-devices.test.ts.)
import { existsSync, readFileSync } from 'node:fs'
import { type Address, type Hex, decodeFunctionData, getAddress, hexToBytes, parseEther } from 'viem'
import { beforeAll, describe, expect, it, onTestFinished, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all } from '../src/lib/db'
import { FLAT_DEADLINE_WINDOW, blockTime } from '../src/lib/flat-deadline'
import { clockTime } from '../src/lib/flat-refusals'
import { flatNetworkName } from '../src/lib/flat-networks'
import { JOIN_REFUSED, addDevice, checkJoin, inviteDevice, joinWallet, readAnswer } from '../src/lib/flat-device-join'
import { removeDevice, walletDevices } from '../src/lib/flat-devices'
import { type Local, OWNER_ABI, WORDS_ROW, blockRow, connectFlat, flatPayment, readFlat, setupFlat, stored } from '../src/lib/flat-owner'
import { WORDS_CHANGE_REFUSED, handedOn, makeWords, ownWords, readWords, sendWords, signWords, standsAt, takeNewWords, takeOldWords, unfinishedWords } from '../src/lib/flat-words'
import type { Core } from '../src/lib/keylog'
import { type OwnCallOf, OwnCallReady, OwnNotSent, mayOwnSign, ownCallDeadline, ownLocal, timeLeft } from '../src/lib/own-manage'
import { callJson, sendPageLink } from '../src/lib/own-send'
import { MULTISEND, batchCalls, safeTx } from '../src/lib/safe'
import * as admin from '../src/wasm/admin.js'
import { directCore, freshDb, wasm } from './flat-helpers'
import { another } from './second-chain'
import { plain, sendPage } from './send-page-script'

await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})
const built = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') || process.env.FLAT_OWNER_TESTS === '1'
const quiet = () => {}
const to = getAddress('0x00000000000000000000000000000000000000ab')
beforeAll(() => { admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) }) })

async function browser() {
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? quiet) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  onTestFinished(async () => {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
  })
  /** how often the manager's key has signed */
  const signed = async () => (await all<StatelessRecord>(db, 'stateless')).filter(r => r.signer === 'member').length
  return { env, manager, signed }
}
async function chain(): Promise<Local> {
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill(); vi.unstubAllEnvs() })
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  vi.stubEnv('VITE_FLAT_RPC', url)
  return connectFlat(url)
}
/** A manager that must not be asked: a look at the chain signs nothing. */
const idle: Core = { call: async () => { throw new Error('asked to sign') } }
/** The call a flow hands out for the own account; it fails the test where the flow ends or fails otherwise. */
async function handedOut(flow: Promise<unknown>): Promise<OwnCallOf> {
  const e = await flow.then(() => new Error('The flow ended without a call.'), (e: unknown) => e)
  if (!(e instanceof OwnCallReady)) throw e
  return e.call
}
/** What the site's sending page says of the call (it takes the test networks only: read as Base Sepolia's). */
function onPage(call: OwnCallOf) {
  const c = { ...call, chain: 84532 }
  const read = sendPage.parseInput(sendPageLink('https://site.example/send/', c))
  expect(plain(sendPage.parseInput(callJson(c)))).toEqual(plain(read))
  return plain(sendPage.describe(read))
}
/** a row's place in its group, as the page names it */
const inGroup = (row: bigint) => row & ((1n << 64n) - 1n)
const editOf = (data: Hex) => {
  const { functionName, args } = decodeFunctionData({ abi: OWNER_ABI, data })
  expect(functionName).toBe('edit')
  const [signer, row, key, signed, possession, survivor] = args as readonly [bigint, bigint, { material: Hex; rights: number }, { deadline: bigint; proof: Hex }, Hex, bigint]
  return { signer, row, key, deadline: signed.deadline, proof: signed.proof, possession, survivor }
}

describe('the connection for the own account', () => {
  it('asks no relayer, hands the call out where the flow would send, and a look signs nothing', async () => {
    const local = { chain: 84532, relayer: 'https://relayer.example', testnet: true, send: async () => { throw new Error('Direct sends are disabled on the test networks.') } } as unknown as Local
    const own = ownLocal(local)
    expect([own.relayer, own.own, own.testnet, own.chain]).toEqual([undefined, 'send', true, 84532])
    const call = await handedOut(own.send(to, '0x1234'))
    expect(call).toEqual({ chain: 84532, to, data: '0x1234' })
    await expect(own.send(to, '0x1234', 1n)).rejects.toThrow('carries no ETH')
    // the wallet's own connection is as it was
    expect(local.relayer).toBe('https://relayer.example')
    mayOwnSign(own)
    mayOwnSign(local)
    const look = ownLocal(local, true)
    expect(look.own).toBe('check')
    expect(() => mayOwnSign(look)).toThrow(OwnNotSent)
    expect((() => { try { mayOwnSign(look, true) } catch (e) { return e } })()).toMatchObject({ moved: true, message: 'Your wallet’s keys changed since this was signed. Prepare what is left again.' })
    expect(new OwnNotSent().message).toBe('It isn’t on the chain yet.')
  })

  it('holds no earlier refusal of the relayer against it: the flows ask for one only on a connection that names a relayer', () => {
    // (a held refusal needs a test network's build: the flows themselves are run below without one)
    const source = (file: string) => readFileSync(new URL(`../src/lib/${file}`, import.meta.url), 'utf8')
    expect(source('flat-devices.ts')).toContain("if (relayer && testnet) heldRefusal('/flat/remove', true, chain)")
    expect(source('flat-device-join.ts')).toContain("if (relayer && testnet) heldRefusal('/flat/device', true, chain)")
    expect(ownLocal({ chain: 84532, relayer: 'https://relayer.example', testnet: true } as unknown as Local).relayer).toBeUndefined()
  })

  it('reads the deadline of a call, the earliest of a batch, and of nothing else', () => {
    expect(() => ownCallDeadline({ to, data: '0x6a761202' })).toThrow()
    expect(() => ownCallDeadline({ to: MULTISEND.address, data: '0x8d80ff0a' })).toThrow()
    // the time left, as the fold says it
    const at = (seconds: number) => timeLeft(1_800_000_000n, (1_800_000_000 - seconds) * 1000)
    expect([at(3600).left, at(3599).left, at(120).left, at(119).left, at(60).left, at(59).left, at(0).left]).toEqual(['60 minutes', '59 minutes', '2 minutes', '1 minute', '1 minute', '59 seconds', '0 seconds'])
    expect([at(1).over, at(0).over, at(-5).over]).toEqual([false, true, true])
    expect(at(-5).left).toBe('0 seconds')
  })
})

describe.skipIf(!built)('a management call from the own account', () => {
  it('adds a device and removes it again: signed in the wallet, sent by an ordinary account', async () => {
    const local = await chain()
    const [a, b] = [await browser(), await browser()]
    const wallet = await setupFlat(a.env, a.manager, local)
    await local.send(wallet.safe, '0x', parseEther('1'))
    const own = ownLocal(local)
    const look = ownLocal(local, true)

    // --- a new device
    const code = await inviteDevice(a.env, local)
    const joining = await joinWallet(b.env, local, code)
    const read = await readAnswer(a.env, local, code, joining.answer)
    // a look before anything is signed: nothing is signed for it
    const before = await a.signed()
    await expect(addDevice(a.env, idle, look, code, read)).rejects.toThrow(OwnNotSent)
    expect(await a.signed()).toBe(before)
    // prepared: the manager's key signs once, and the call is handed out, not sent
    const add = await handedOut(addDevice(a.env, a.manager, own, code, read))
    expect(await a.signed()).toBe(before + 1)
    expect([add.chain, add.to]).toEqual([31337, wallet.owner])
    const grant = editOf(add.data)
    expect([grant.row, grant.signer, grant.survivor, grant.key.material]).toEqual([blockRow(1), 0n, 0n, read.material])
    expect(await checkJoin(b.env, local)).toBe('waiting')
    // until when: what the wallet's code gave, within the hour
    const deadline = ownCallDeadline(add)
    expect(deadline).toBe(grant.deadline)
    const now = await blockTime(local.client)
    expect(deadline > now && deadline <= now + FLAT_DEADLINE_WINDOW).toBe(true)
    // the sending page reads it, and says what the key may do
    const said = onPage(add)
    expect(said).toMatchObject({ kind: 'signer', target: wallet.owner.toLowerCase(), fee: null, deadline: Number(deadline) })
    expect(said.lines.map(l => l.text)).toEqual([
      `It puts the key ${read.material.slice(0, 10)}…${read.material.slice(-8)} in row ${inGroup(blockRow(1))} of group 1 of this signer contract, for the Safe ${wallet.safe.toLowerCase()}.`,
      'This key approves the Safe’s transactions and signs messages for the Safe.',
    ])
    // looked at again, or prepared again: the same call, and the key doesn't sign twice
    expect(await handedOut(addDevice(a.env, idle, look, code, read))).toEqual(add)
    expect(await handedOut(addDevice(a.env, idle, own, code, read))).toEqual(add)
    expect(await a.signed()).toBe(before + 1)
    // With minutes left, too few for the relayer's way: the wallet's own way says so, and a look
    // for the own account still hands the call out, as it can land until its deadline.
    await local.client.request({ method: 'evm_increaseTime' as never, params: [3100] as never })
    await local.client.request({ method: 'evm_mine' as never, params: [] as never })
    await expect(addDevice(a.env, idle, local, code, read)).rejects.toThrow(JOIN_REFUSED.stale)
    expect(await handedOut(addDevice(a.env, idle, look, code, read))).toEqual(add)
    expect(deadline).toBeGreaterThan(await blockTime(local.client))
    // an ordinary account sends it, and the look finds it
    await local.send(add.to, add.data)
    await addDevice(a.env, idle, look, code, read)
    expect(await checkJoin(b.env, local)).toBe('joined')
    // the new device pays
    const { nonce } = await readFlat(b.env, local)
    await flatPayment(b.env, local, { kind: 'eth', nonce, to, value: 5n })
    expect(await local.client.getBalance({ address: to })).toBe(5n)

    // --- its removal
    const list = await walletDevices(a.env, local)
    const device = list.devices.find(d => !d.mine)!
    expect(device.keys.map(k => k.row)).toEqual([blockRow(1)])
    const signedBefore = await a.signed()
    await expect(removeDevice(a.env, idle, look, device)).rejects.toThrow(OwnNotSent)
    const removal = await handedOut(removeDevice(a.env, a.manager, own, device))
    expect(await a.signed()).toBe(signedBefore + 1)
    // one key: one call of the wallet's signer contract, which empties the row
    expect(removal.to).toBe(wallet.owner)
    const gone = editOf(removal.data)
    expect([gone.row, BigInt(gone.key.material), gone.key.rights, gone.possession]).toEqual([blockRow(1), 0n, 0, '0x'])
    expect(ownCallDeadline(removal)).toBe(gone.deadline)
    expect(onPage(removal).lines.map(l => l.text)).toEqual([`It removes the key in row ${inGroup(blockRow(1))} of group 1 of this signer contract.`])
    // nothing was sent: the device is in the list, and the look says so with the same call
    expect((await walletDevices(a.env, local)).devices.length).toBe(2)
    expect(await handedOut(removeDevice(a.env, idle, look, device))).toEqual(removal)
    expect(await a.signed()).toBe(signedBefore + 1)
    await local.send(removal.to, removal.data)
    await removeDevice(a.env, idle, look, device)
    expect((await walletDevices(a.env, local)).devices.map(d => d.mine)).toEqual([true])
    // done already: preparing it again signs nothing and hands nothing out
    await removeDevice(a.env, idle, own, device)
    // sent a second time by someone who kept the data, it fails and changes nothing
    await expect(local.send(removal.to, removal.data)).rejects.toThrow()
  }, 120_000)

  it('changes the recovery words: one call for the network, and the change is settled once the chain shows it', async () => {
    const local = await chain()
    const a = await browser()
    const { env, manager } = a
    const wallet = await setupFlat(env, manager, local)
    const old = (await manager.call<string[]>('managerWords', { seed: hexToBytes((await stored(env.db) as unknown as { managerSeed: Hex }).managerSeed) })).join(' ')
    const networks = [{ chain: local.chain, local }]
    const read = await readWords(env, networks)
    const next = await makeWords(manager)
    // nothing signed yet: nothing to hand out
    await ownWords(env, ownLocal(local))
    await signWords(env, manager, read, { old: await takeOldWords(manager, read, old), next: next.seed }, quiet)
    expect(await unfinishedWords(env.db)).toEqual([31337])
    const waiting = (await readWords(env, networks)).networks[0]
    expect(waiting).toMatchObject({ state: 'old', ready: true })
    // only on a connection for the own account
    expect(() => ownWords(env, local)).toThrow('own account')

    const signed = await a.signed()
    const call = await handedOut(ownWords(env, ownLocal(local)))
    // both keys in one call, through Safe's batch contract: the manager's key, then the words' own payment key
    expect(call.to).toBe(MULTISEND.address)
    const said = onPage(call)
    expect(said).toMatchObject({ kind: 'batch', fee: null, deadline: Number(ownCallDeadline(call)) })
    expect(said.targets).toEqual([{ address: MULTISEND.address.toLowerCase(), is: 'batcher' }, { address: wallet.owner.toLowerCase(), is: 'signer' }])
    // nothing is signed for it, and a look hands out the same
    expect(await handedOut(ownWords(env, ownLocal(local, true)))).toEqual(call)
    expect(await a.signed()).toBe(signed)
    expect((await readWords(env, networks)).networks[0]).toMatchObject({ state: 'old', ready: true })

    await local.send(call.to, call.data)
    await ownWords(env, ownLocal(local, true))
    // settled: the change is forgotten, and the wallet's keys are the new words'
    expect(await unfinishedWords(env.db)).toBeUndefined()
    const after = (await readWords(env, networks)).networks[0]
    expect(after).not.toHaveProperty('ready')
    expect('key' in after && 'key' in waiting && after.key !== waiting.key).toBe(true)
    const row = await local.client.readContract({ address: wallet.owner as Address, abi: OWNER_ABI, functionName: 'rowAt', args: [WORDS_ROW] })
    expect(BigInt(row.key.material)).not.toBe(0n)
    // sent again by someone who kept the data, it fails
    await expect(local.send(call.to, call.data)).rejects.toThrow()
    // and again: nothing left to do
    await ownWords(env, ownLocal(local))
  }, 120_000)

  it('changes the words network by network: where one approval runs out, only that network is approved again', async () => {
    const [here, there] = [await chain(), await another()]
    const a = await browser()
    const { env, manager } = a
    await setupFlat(env, manager, here)
    const first = (await manager.call<string[]>('managerWords', { seed: hexToBytes((await stored(env.db) as unknown as { managerSeed: Hex }).managerSeed) })).join(' ')
    const networks = [{ chain: here.chain, local: here }, { chain: there.chain, local: there }]
    const shown = async () => (await readWords(env, networks)).networks.map(n => [n.chain, n.state, !!n.ready])
    // A first change, sent directly, sets the wallet up on the second network too.
    const start = await readWords(env, networks)
    const second = await makeWords(manager)
    await signWords(env, manager, start, { old: await takeOldWords(manager, start, first), next: second.seed }, quiet)
    expect((await sendWords(env, networks, quiet)).map(n => n.state)).toEqual(['new', 'new'])
    const secondText = second.words.join(' ')

    // The next one is approved for both, and the own account sends the first network's call.
    const read = await readWords(env, networks)
    const third = await makeWords(manager)
    await signWords(env, manager, read, { old: await takeOldWords(manager, read, secondText), next: third.seed }, quiet)
    expect(await shown()).toEqual([[31337, 'old', true], [31338, 'old', true]])
    const call = await handedOut(ownWords(env, ownLocal(here)))
    expect(call.chain).toBe(31337)
    await here.send(call.to, call.data)
    await ownWords(env, ownLocal(here, true))
    // which networks are done, and which are still open
    expect(await unfinishedWords(env.db)).toEqual([31338])
    expect(await shown()).toEqual([[31337, 'new', false], [31338, 'old', true]])

    // Too late on the second network: nothing is handed out there, and it shows as not approved.
    await there.client.request({ method: 'evm_increaseTime' as never, params: [7200] as never })
    await there.client.request({ method: 'evm_mine' as never, params: [] as never })
    await expect(ownWords(env, ownLocal(there))).rejects.toThrow(WORDS_CHANGE_REFUSED.ownStale(flatNetworkName(31338)))
    expect(await shown()).toEqual([[31337, 'new', false], [31338, 'old', false]])
    expect(await unfinishedWords(env.db)).toEqual([31338])

    // The change goes on: approved again for that network alone, with both sets of words.
    const late = await readWords(env, networks)
    const block = await here.client.getBlockNumber()
    await signWords(env, manager, late, { old: await takeOldWords(manager, late, secondText), next: await takeNewWords(manager, late, third.words.join(' ')) }, quiet)
    expect(await shown()).toEqual([[31337, 'new', false], [31338, 'old', true]])
    // nothing more for the network that has the new words
    await ownWords(env, ownLocal(here))
    const again = await handedOut(ownWords(env, ownLocal(there)))
    expect(again.chain).toBe(31338)
    expect(ownCallDeadline(again)).toBeGreaterThan(ownCallDeadline(call))
    await there.send(again.to, again.data)
    await ownWords(env, ownLocal(there, true))
    expect(await unfinishedWords(env.db)).toBeUndefined()
    // both networks have the same new words, and nothing was sent twice where it had landed
    const done = (await readWords(env, networks)).networks
    expect(done.map(n => [n.chain, n.state, !!n.ready])).toEqual([[31337, 'old', false], [31338, 'old', false]])
    expect(done[0].key).toBe(done[1].key)
    expect(done[0].key).not.toBe(read.networks[0].key)
    expect(await here.client.getBlockNumber()).toBe(block)
  }, 240_000)

  it('hands the signed change out until its deadline, and nothing once its approval no longer counts', async () => {
    const local = await chain()
    const { env, manager } = await browser()
    await setupFlat(env, manager, local)
    const old = (await manager.call<string[]>('managerWords', { seed: hexToBytes((await stored(env.db) as unknown as { managerSeed: Hex }).managerSeed) })).join(' ')
    const networks = [{ chain: local.chain, local }]
    const read = await readWords(env, networks)
    await signWords(env, manager, read, { old: await takeOldWords(manager, read, old), next: (await makeWords(manager)).seed }, quiet)
    const pass = async (seconds: number) => {
      await local.client.request({ method: 'evm_increaseTime' as never, params: [seconds] as never })
      await local.client.request({ method: 'evm_mine' as never, params: [] as never })
    }
    // Less than five minutes before its deadline: too late for the relayer, so it shows as not
    // approved. The own account sends it itself, so a look still hands it out, and doesn't say
    // that it no longer counts while it can land.
    await pass(3400)
    expect((await readWords(env, networks)).networks[0]).not.toHaveProperty('ready')
    const call = await handedOut(ownWords(env, ownLocal(local, true)))
    expect(ownCallDeadline(call)).toBeGreaterThan(await blockTime(local.client))
    expect((await readWords(env, networks)).networks[0].handed).toBe(String(ownCallDeadline(call)))
    await expect(readWords(env, networks, true)).rejects.toThrow('can still be sent until')
    // past it: nothing is handed out, the wallet no longer holds other new words back, and the chain refuses the call
    await pass(400)
    await expect(ownWords(env, ownLocal(local))).rejects.toThrow(WORDS_CHANGE_REFUSED.ownStale(flatNetworkName(31337)))
    expect((await readWords(env, networks)).networks[0]).not.toHaveProperty('handed')
    expect((await readWords(env, networks, true)).to).toBeUndefined()
    await expect(local.send(call.to, call.data)).rejects.toThrow()
    expect(await unfinishedWords(env.db)).toEqual([31337])
  }, 120_000)

  it('remembers a change it handed out: no other new words while it can be sent, and the rest where a stranger sent its first half alone', async () => {
    const local = await chain()
    const a = await browser()
    const { env, manager } = a
    await setupFlat(env, manager, local)
    const old = (await manager.call<string[]>('managerWords', { seed: hexToBytes((await stored(env.db) as unknown as { managerSeed: Hex }).managerSeed) })).join(' ')
    const networks = [{ chain: local.chain, local }]
    const read = await readWords(env, networks)
    await signWords(env, manager, read, { old: await takeOldWords(manager, read, old), next: (await makeWords(manager)).seed }, quiet)
    // signed, and not handed out: other new words can still be made
    expect(handedOn((await readWords(env, networks)).networks)).toBeUndefined()
    expect((await readWords(env, networks, true)).to).toBeUndefined()

    const signed = await a.signed()
    const call = await handedOut(ownWords(env, ownLocal(local)))
    const deadline = ownCallDeadline(call)
    // kept with the change in this browser, so a wallet opened again reads it too: until when, and on which network
    const now = await readWords(env, networks)
    expect(now.networks[0]).toMatchObject({ state: 'old', ready: true, handed: String(deadline) })
    const at = clockTime(new Date(Number(deadline) * 1000))
    expect(handedOn(now.networks)).toEqual({ chains: [31337], at })
    // Other new words would leave this call valid for the ones it was signed for: refused, with why.
    const refusal = WORDS_CHANGE_REFUSED.handed(flatNetworkName(31337), at)
    expect(refusal).toBe(`You prepared this change on ${flatNetworkName(31337)} for your own account to send. It can still be sent until ${at}, so other new words can’t be made before then.`)
    await expect(readWords(env, networks, true)).rejects.toThrow(refusal)
    // prepared again after that: the same call, and nothing is signed
    expect(await handedOut(ownWords(env, ownLocal(local)))).toEqual(call)
    expect(await a.signed()).toBe(signed)

    // A stranger who has the data sends its first half alone: the new words manage the wallet, and
    // their own payment key is missing. The whole call can't land any more; the wallet hands out the rest.
    const [half, rest] = batchCalls(safeTx({ to: call.to, data: call.data, operation: 1, nonce: 0n }))!
    await local.send(half.to, half.data)
    await expect(local.send(call.to, call.data)).rejects.toThrow()
    const halfway = await readWords(env, networks)
    expect(halfway.networks[0]).toMatchObject({ state: 'half', ready: true, handed: String(deadline) })
    // against these new words the chain isn't done, so nothing shows as done
    expect(standsAt(halfway, halfway.to!, halfway.payment).map(n => n.state)).toEqual(['half'])
    const left = await handedOut(ownWords(env, ownLocal(local, true)))
    expect(batchCalls(safeTx({ to: left.to, data: left.data, operation: 1, nonce: 0n }))).toEqual([rest])
    expect(await a.signed()).toBe(signed)
    await local.send(left.to, left.data)
    await ownWords(env, ownLocal(local, true))
    expect(await unfinishedWords(env.db)).toBeUndefined()
    // the change is forgotten: read against its new words, the chain shows them
    const done = await readWords(env, networks)
    expect(handedOn(done.networks)).toBeUndefined()
    expect(standsAt(done, halfway.to!, halfway.payment).map(n => n.state)).toEqual(['new'])
    // and against other words, as after a change that another view of the wallet replaced, it doesn't
    expect(standsAt(done, `0x${'77'.repeat(32)}`).map(n => n.state)).toEqual(['old'])
  }, 120_000)

  it('in a build that names a relayer, the flows for the own account ask it nothing, and of two calls prepared for the same keys only one lands', async () => {
    const direct = await chain()
    const [a, b, c] = [await browser(), await browser(), await browser()]
    const wallet = await setupFlat(a.env, a.manager, direct)
    const old = (await a.manager.call<string[]>('managerWords', { seed: hexToBytes((await stored(a.env.db) as unknown as { managerSeed: Hex }).managerSeed) })).join(' ')
    // one device is there already, and another one has answered the wallet's code
    const first = await inviteDevice(a.env, direct)
    await addDevice(a.env, a.manager, direct, first, await readAnswer(a.env, direct, first, (await joinWallet(b.env, direct, first)).answer))
    const code = await inviteDevice(a.env, direct)
    const read = await readAnswer(a.env, direct, code, (await joinWallet(c.env, direct, code)).answer)
    const device = (await walletDevices(a.env, direct)).devices.find(d => !d.mine)!

    // From here on the build names a relayer, and any request to it fails the test.
    const RELAY = 'http://127.0.0.1:9'
    vi.stubEnv('VITE_FLAT_RELAYER', RELAY)
    const asked: string[] = []
    const real = globalThis.fetch
    const spy = vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
      const url = typeof input === 'string' ? input : input instanceof URL ? input.href : input.url
      if (url.startsWith(RELAY)) {
        asked.push(url)
        throw new Error('The relayer was asked.')
      }
      return real(input, init)
    })
    onTestFinished(() => spy.mockRestore())
    const named = await connectFlat()
    expect(named.relayer).toBe(RELAY)
    // the wallet's own connection sends nothing there, and its flows would go to the relayer
    await expect(named.send(wallet.owner, '0x')).rejects.toThrow('Direct sends are disabled')
    const [own, look] = [ownLocal(named), ownLocal(named, true)]
    /** an ordinary account sends what was handed out */
    const send = async ({ to, data }: OwnCallOf) => {
      const hash = await direct.client.sendTransaction({ chain: null, account: direct.account, to, data })
      return (await direct.client.waitForTransactionReceipt({ hash })).status
    }

    // --- a removal and a new device, both prepared for the keys as they are now
    const removal = await handedOut(removeDevice(a.env, a.manager, own, device))
    const add = await handedOut(addDevice(a.env, a.manager, own, code, read))
    expect(await send(add)).toBe('success')
    await addDevice(a.env, idle, look, code, read)
    expect(await checkJoin(c.env, direct)).toBe('joined')
    // the removal was signed for the keys before that: it can't land, and a look says that the keys changed
    expect(await send(removal)).toBe('reverted')
    const moved = await removeDevice(a.env, idle, look, device).catch((e: unknown) => e)
    expect(moved).toBeInstanceOf(OwnNotSent)
    expect((moved as OwnNotSent).moved).toBe(true)
    // prepared again, for the keys as they are: it lands
    const again = await handedOut(removeDevice(a.env, a.manager, own, device))
    expect(again).not.toEqual(removal)
    expect(await send(again)).toBe('success')
    await removeDevice(a.env, idle, look, device)
    expect((await walletDevices(a.env, direct)).devices.filter(d => !d.mine)).toHaveLength(1)

    // --- the recovery words
    const networks = [{ chain: named.chain, local: named }]
    const before = await readWords(a.env, networks)
    await signWords(a.env, a.manager, before, { old: await takeOldWords(a.manager, before, old), next: (await makeWords(a.manager)).seed }, quiet)
    const words = await handedOut(ownWords(a.env, own))
    expect(await send(words)).toBe('success')
    await ownWords(a.env, look)
    expect(await unfinishedWords(a.env.db)).toBeUndefined()

    expect(asked).toEqual([])
  }, 240_000)
})
