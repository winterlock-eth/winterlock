// One more browser that pays from a wallet (src/lib/flat-device-join.ts): the two texts, and on a local
// chain a browser that joins, pays, is removed and joins again.
import { existsSync } from 'node:fs'
import { getAddress, keccak256, parseEther, toHex } from 'viem'
import { describe, expect, it, onTestFinished, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all, get } from '../src/lib/db'
import { removeDevice, walletDevices } from '../src/lib/flat-devices'
import { type Invite, JOIN_REFUSED, addDevice, checkJoin, currentJoin, inviteDevice, inviteText, joinWallet, leaveJoin, readAnswer, readInvite } from '../src/lib/flat-device-join'
import {
  NO_WORDS, RemovedKeyError, blockRow, connectFlat, flatMessage, flatPayment, grantTeamKey, prepareEnrollment, readFlat, readPendingFlat, replaceFlatDevice,
  setupFlat, stored,
} from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import type { PaymentType } from '../src/lib/signer-request'
import { directCore, freshDb, randAddress, wasm } from './flat-helpers'

await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})
const artifacts = existsSync('../contracts/out/LeanSphincs160Profile.sol/LeanSphincs160Profile.json')
const localTest = it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')

const word = (n: number) => keccak256(toHex(n))
const INVITE: Invite = {
  chain: 11155111, manager: word(1), block: 3, type: 'leanSphincs160', head: { digest: word(2), epoch: 1n, writes: 7n }, deadline: 1_798_500_000n,
}

describe('a wallet’s code', () => {
  it('says the wallet, the place, the head and the deadline, in one short text', () => {
    const code = inviteText(INVITE)
    expect(code).toMatch(/^winterlock-join-1\.[A-Za-z0-9_-]+$/)
    expect(code.length).toBeLessThan(160)
    expect(readInvite(code)).toEqual(INVITE)
    // as a chat or a mail may break it
    expect(readInvite(`  ${code.slice(0, 60)}\n${code.slice(60)}\n`)).toEqual(INVITE)
  })

  it('refuses one that is cut, changed, of another kind, or names no block or type', () => {
    const code = inviteText(INVITE)
    const flipped = code.slice(0, 40) + (code[40] === 'A' ? 'B' : 'A') + code.slice(41)
    for (const bad of ['', 'hello', code.slice(0, -1), code.slice(1), flipped, code.replace('join', 'key'), inviteText({ ...INVITE, block: 16 })])
      expect(() => readInvite(bad), bad).toThrow(JOIN_REFUSED.code)
  })
})

async function browser() {
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  onTestFinished(async () => {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
  })
  return { env, manager, kinds: async () => (await all<StatelessRecord>(db, 'stateless')).map(r => r.kind) }
}
const to = getAddress('0x00000000000000000000000000000000000000ab')

describe('a browser that joins', () => {
  localTest.each<PaymentType>(['leanSphincs160', 'leanSphincsF'])('pays beside the first one with a key of its own, is removed, and joins again (%s)', async (type) => {
    const { proc, url } = await startFlatLocal()
    onTestFinished(() => { proc.kill(); vi.unstubAllEnvs() })
    vi.stubEnv('VITE_FLAT_RPC', url)
    const local = await connectFlat(url)
    const [a, b, c] = [await browser(), await browser(), await browser()]
    const wallet = await setupFlat(a.env, a.manager, local, undefined, type)
    await local.send(wallet.safe, '0x', parseEther('1'))
    const pay = async (who: typeof a, value: bigint) => {
      const { nonce } = await readFlat(who.env, local)
      const before = await local.client.getBalance({ address: to })
      await flatPayment(who.env, local, { kind: 'eth', nonce, to, value })
      expect(await local.client.getBalance({ address: to })).toBe(before + value)
      const pending = await readPendingFlat(who.env, local)
      if (pending) throw new Error('still pending')
    }

    // The code stays the same while it can be answered, and names the first empty block.
    const code = await inviteDevice(a.env, local)
    expect(await inviteDevice(a.env, local)).toBe(code)
    // whatever type the first key has: a member allows leanSPHINCS:160-v1 from its creation
    expect(readInvite(code)).toMatchObject({ chain: 31337, block: 1, type: 'leanSphincs160' })

    // The answer: a key, sealed, for the wallet the code names; not a wallet of its own yet.
    const joining = await joinWallet(b.env, local, code)
    expect(joining).toMatchObject({ chain: 31337, safe: wallet.safe })
    expect(await currentJoin(b.env, local)).toEqual(joining)
    // the whole answer again for the same code, by the same key
    expect(await joinWallet(b.env, local, code)).toEqual(joining)
    expect(await b.kinds()).toEqual(['flat-possession'])
    const raw = await get<Record<string, unknown>>(b.env.db, 'settings', 'flat-owner.v1')
    expect([!!raw?.sealed, raw?.value]).toEqual([true, undefined])
    expect(await checkJoin(b.env, local)).toBe('waiting')
    await expect(readFlat(b.env, local)).rejects.toThrow('Confirm the wallet setup first.')
    await expect(prepareEnrollment(b.env, b.manager, local)).rejects.toThrow('cannot start a new enrollment')
    // not in a browser with a wallet
    await expect(joinWallet(a.env, local, code)).rejects.toThrow(JOIN_REFUSED.taken)

    // The review shows the words the new browser shows. Another text, or an answer that was changed, is refused.
    const read = await readAnswer(a.env, local, code, joining.answer)
    expect(read).toMatchObject({ chain: 31337, safe: wallet.safe, type: 'leanSphincs160', code: joining.code, answer: joining.answer })
    await expect(readAnswer(a.env, local, code, code)).rejects.toThrow(JOIN_REFUSED.answer)
    await expect(readAnswer(a.env, local, code, joining.answer.slice(0, -9))).rejects.toThrow(JOIN_REFUSED.answer)

    const kinds = await a.kinds()
    // Two browsers answered the code. The words compared were this one's, so the other one's key is
    // refused, though its answer is as good, and nothing is signed.
    const other = await joinWallet(c.env, local, code)
    await expect(addDevice(a.env, a.manager, local, code, { ...read, answer: other.answer })).rejects.toThrow(JOIN_REFUSED.changed)
    expect(await a.kinds()).toEqual(kinds)

    // Not delivered, then granted by the same approval. A second hold signs and sends nothing.
    await expect(addDevice(a.env, a.manager, { ...local, send: async () => { throw new Error('lost') } }, code, read)).rejects.toThrow('lost')
    const idle: Core = { call: async () => { throw new Error('asked twice') } }
    await addDevice(a.env, idle, local, code, read)
    expect(await a.kinds()).toEqual([...kinds, 'flat-grant'])
    await addDevice(a.env, a.manager, { ...local, send: async () => { throw new Error('sent') } }, code, read)
    expect(await checkJoin(b.env, local)).toBe('joined')
    expect(await currentJoin(b.env, local)).toBeUndefined()

    // Both pay, each with its own key, and the Safe stays verified for both.
    const joined = await readFlat(b.env, local)
    expect(joined).toMatchObject({ owner: wallet.owner, safe: wallet.safe, row: blockRow(1), verifiedQuorum: true })
    expect(await readFlat(a.env, local)).not.toHaveProperty('row')
    await pay(b, 5n)
    await pay(a, 6n)
    await pay(b, 7n)
    expect(await flatMessage(b.env, local, word(5))).toMatch(/^0x/)
    const list = await walletDevices(b.env, local)
    expect([list.joined, list.devices.map(d => [d.block, d.mine])]).toEqual([true, [[1, true], [0, false]]])
    expect(list.devices[0].code).toBe(joining.code)

    // It has none of what the words' key signs.
    expect(await stored(b.env.db)).not.toHaveProperty('managerSeed')
    for (const refused of [
      () => inviteDevice(b.env, local), () => removeDevice(b.env, b.manager, local, list.devices[1]),
      () => grantTeamKey(b.env, b.manager, local, randAddress()), () => replaceFlatDevice(b.env, b.manager, local, joined),
    ]) await expect((async () => refused())()).rejects.toThrow(NO_WORDS)

    // A code that another device was added on is out of date, for both sides.
    const [second] = [await inviteDevice(a.env, local)]
    expect(readInvite(second).block).toBe(2)
    const third = await joinWallet(c.env, local, second)
    const readThird = await readAnswer(a.env, local, second, third.answer)
    await removeDevice(a.env, a.manager, local, (await walletDevices(a.env, local)).devices[1])
    await expect(addDevice(a.env, a.manager, local, second, readThird)).rejects.toThrow(JOIN_REFUSED.moved)
    expect(await checkJoin(c.env, local)).toBe('stale')
    await expect(joinWallet(c.env, local, second)).rejects.toThrow(JOIN_REFUSED.stale)

    // The removed browser can't sign any more, and says so.
    await expect(readFlat(b.env, local)).rejects.toThrow(RemovedKeyError)
    await expect(flatPayment(b.env, local, { kind: 'eth', nonce: 3n, to, value: 1n })).rejects.toThrow('no longer authorized')
    await pay(a, 8n)

    // It joins again with a new key, in the block that is free now; so does the third, with the key it had.
    const again = await inviteDevice(a.env, local)
    expect(readInvite(again).block).toBe(1)
    const back = await joinWallet(b.env, local, again)
    expect(back.code).not.toBe(joining.code)
    await expect(readAnswer(a.env, local, again, joining.answer)).rejects.toThrow(JOIN_REFUSED.other)
    await addDevice(a.env, a.manager, local, again, await readAnswer(a.env, local, again, back.answer))
    expect(await checkJoin(b.env, local)).toBe('joined')
    await pay(b, 9n)
    const last = await joinWallet(c.env, local, await inviteDevice(a.env, local))
    expect([last.code, last.answer === third.answer]).toEqual([third.code, false])
    // or leaves it, while it isn't granted
    await leaveJoin(c.env)
    expect(await currentJoin(c.env, local)).toBeUndefined()
    await expect(leaveJoin(b.env)).rejects.toThrow(JOIN_REFUSED.taken)
  }, 180_000)
})
