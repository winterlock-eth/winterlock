import { existsSync } from 'node:fs'
import { type Hex, createTestClient, getAddress, http } from 'viem'
import { expect, it, onTestFinished, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all, putSetting, setting } from '../src/lib/db'
import { type Action, type Report, reconcile } from '../src/lib/flat-chains'
import { openGuardian, signGuardian } from '../src/lib/flat-guardian'
import type { Core } from '../src/lib/keylog'
import { directCore, freshDb, wasm } from './flat-helpers'

const artifacts = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json')
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('resumes verifier retirement and independent recovery on just the missing chains', async () => {
  const a = await startFlatLocal()
  onTestFinished(() => { a.proc.kill() })
  const b = await startFlatLocal(0, 31338)
  onTestFinished(() => { b.proc.kill() })
  const env = { ...await freshDb(), core: directCore() }
  const guardian = { ...await freshDb(), core: directCore() }
  const session = flatManagerOps(wasm)
  const member: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  onTestFinished(async () => {
    vi.restoreAllMocks()
    await member.call('forget')
    env.db.close()
    guardian.db.close()
  })
  const node = createTestClient({ mode: 'anvil', transport: http(a.url) })
  const urls: [string, string] = [a.url, b.url]
  const run = (action: Action, input?: string) => reconcile(env, member, urls, action, input)
  function complete(r: Report) {
    expect(r.views.map(v => v.error)).toEqual([undefined, undefined])
    expect(r.complete).toBe(true)
  }
  const setup = await run('setup')
  complete(setup)
  await expect(openGuardian(env)).rejects.toThrow('separate')
  const key = await openGuardian(guardian)
  await expect(reconcile(guardian, member, urls, 'setup')).rejects.toThrow('separate')
  const fetch = globalThis.fetch
  let count = 0
  let drop = true
  let before: Hex | undefined
  vi.spyOn(globalThis, 'fetch').mockImplementation(async (url, opts) => {
    const body = JSON.parse(String(opts?.body))
    const result = await fetch(url, opts)
    if (String(url).startsWith(a.url)) {
      if (body.method === 'eth_call' && body.params[0].to?.toLowerCase() === setup.safe!.toLowerCase() &&
          body.params[0].data?.startsWith('0x6a761202')) before = body.params[0].data
      if (body.method === 'eth_sendTransaction' && ++count === 2 && drop) {
        drop = false
        throw new Error('dropped rotation response')
      }
    }
    return result
  })
  urls[1] = a.url
  const interrupted = await run('rotate')
  expect(interrupted.views[0].state?.stage).toBe('enabled')
  expect(interrupted.views[1].error).toMatch('31338')
  const partial = await run('resume')
  expect(partial.views[0].state?.stage).toBe('rotated')
  expect(partial.complete).toBe(false)
  expect(count).toBe(4)
  urls[1] = b.url
  const rotated = await run('resume')
  complete(rotated)
  expect(count).toBe(4)
  expect(rotated.views[1].state?.manager).toBe(rotated.views[0].state?.manager)
  expect(rotated.views[0].state?.manager).not.toBe(setup.views[0].state?.manager)
  // Recovery and simulation no longer need even the old verifier's code.
  await node.setCode({ address: getAddress(a.manifest.profiles.leanSphincsF.dependency), bytecode: '0x' })
  complete(await run('simulate'))
  expect(before).toBeDefined()

  const enroll = await run('enroll', key)
  const proofs = await signGuardian(guardian, enroll.request!)
  const [first, second] = JSON.parse(proofs)
  const wrong = await run('apply', JSON.stringify([{ ...first, proof: second.proof }]))
  expect(wrong.views[0].error).toMatch('foreign')
  expect(count).toBe(4)
  complete(await run('apply', proofs))
  await expect(run('apply', proofs)).rejects.toThrow('Stale')
  // Simulate loss of the active manager's secret before the release.
  const stored = await setting<{ rotated: { seed?: Hex }; seed?: Hex }>(env.db, 'flat-chains.v1')
  expect(stored?.seed).toBeUndefined()
  delete stored!.rotated.seed
  await putSetting(env.db, 'flat-chains.v1', stored)
  const snapshot = await node.snapshot()
  const release = await run('recover')
  expect(release.resetChains).toEqual([31337, 31338])
  expect(JSON.parse(release.request!).map((r: { nextEra: string }) => r.nextEra)).toEqual(['2', '2'])
  const foreign = await run('apply', proofs)
  expect(foreign.views.every(v => v.error?.includes('foreign'))).toBe(true)
  const releases = JSON.parse(await signGuardian(guardian, release.request!))
  const half = await run('apply', JSON.stringify([releases[0]]))
  expect(half.views.map(v => v.state?.stage)).toEqual(['recovered', 'enrolled'])
  expect(half.resetChains).toEqual([31338])
  expect(JSON.parse(half.request!)).toEqual([JSON.parse(release.request!)[1]])
  expect(count).toBe(7)
  const call = (local: typeof a) => local.client.call({ account: local.account, to: setup.safe!, data: before! })
  expect(half.views[0].state?.nonce).toBe('0')
  await expect(call(a)).rejects.toThrow()
  const done = await run('apply', JSON.stringify([releases[1]]))
  complete(done)
  complete(await run('simulate'))
  complete(await run('resume'))
  expect(count).toBe(7)
  expect(done.safe).toBe(setup.safe)
  expect(done.owner).toBe(setup.owner)
  for (const { state } of done.views) {
    expect(state).toMatchObject({ manager: release.successor, era: '2', f: 'retired', original: true, nonce: '0' })
    expect(state?.guardian).toBeUndefined()
    expect(state?.device).not.toBe(rotated.views[0].state?.device)
  }
  const records = await all<StatelessRecord>(env.db, 'stateless')
  expect(records.filter(r => r.kind === 'flat-accept')).toHaveLength(2)
  expect(records.some(r => r.key === key)).toBe(false)
  await node.revert({ id: snapshot })
  const rollback = await run('resume')
  expect(rollback.views[0].error).toMatch('backwards')
  expect(rollback.complete).toBe(false)
  expect(rollback.request).toBeUndefined()
  expect(count).toBe(7)
}, 120_000)
