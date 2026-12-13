import { afterEach, describe, expect, it, vi } from 'vitest'
import { adminProposeTx, adminReject, adminSafeView, renewPaymentKeys } from '../src/lib/admin-flows'
import { signaturesOf, treesFor, usesOf } from '../src/lib/db'
import type { SetupRequest, SetupView } from '../src/lib/relayer'
import { safeTx } from '../src/lib/safe'
import { type World, adminWorld } from './admin-world'
import { json, stubNetwork } from './chain-stand-in'
import { randAddress } from './helpers'

afterEach(() => vi.unstubAllGlobals())

const renew = (w: World) => renewPaymentKeys(w.env, w.dev, w.tree, w.step)
const view = (w: World) => adminSafeView(w.env, w.dev, w.chain.id, w.address)
const propose = (w: World) => adminProposeTx(w.env, w.dev, w.chain.id, w.address, safeTx({ to: randAddress(), value: 1n, nonce: BigInt(w.safe.nonce) }), w.step)

describe('payment key renewal', () => {
  it('two spent keys at the last nonce do not authorise a new tree', async () => {
    const w = await adminWorld({ start: 5, nonce: 12 })
    await propose(w)
    await expect(propose(w)).rejects.toThrow(/reserved for cancellation/)
    await adminReject(w.env, w.dev, w.chain.id, w.address, 12, w.step)
    expect(await w.uses()).toHaveLength(2)
    expect((await view(w)).left).toBe(1)
    await expect(renew(w)).rejects.toThrow(/entire range/)
    expect(await treesFor(w.db, w.chain.id, w.address)).toHaveLength(1)
    expect(await signaturesOf(w.db, w.dev.publicKey)).toHaveLength(0)
  })

  it('refuses unsupported profiles, stale enrolments and removed slots before making new keys', async () => {
    const w = await adminWorld({ start: 5, nonce: 13 })
    await expect(renewPaymentKeys(w.env, { ...w.dev, txDevice: 'phone' }, w.tree, w.step)).rejects.toThrow(/cannot renew/)
    await expect(renewPaymentKeys(w.env, w.dev, { ...w.tree, id: 'old' }, w.step)).rejects.toThrow(/changed/)
    w.owner.trees[0].height = 5
    await expect(renew(w)).rejects.toThrow(/changed/)
    w.owner.slots[w.dev.slot] = null
    await expect(renew(w)).rejects.toThrow(/no longer holds/)
    expect(await treesFor(w.db, w.chain.id, w.address)).toHaveLength(1)
    expect(await signaturesOf(w.db, w.dev.publicKey)).toHaveLength(0)
  })

  it('rechecks the slot after building the tree and before signing its certificate', async () => {
    const w = await adminWorld({ start: 5, nonce: 13 })
    const attempt = renewPaymentKeys(w.env, w.dev, w.tree, (_label, progress) => {
      if (progress) w.owner.slots[w.dev.slot] = null
    })
    await expect(attempt).rejects.toThrow(/no longer holds/)
    expect(await signaturesOf(w.db, w.dev.publicKey)).toHaveLength(0)
    expect(w.net.asked.some((u) => u.endsWith('/setup'))).toBe(false)
  })

  it('retries one recorded certificate, waits for on-chain inclusion and keeps the old use log', async () => {
    const w = await adminWorld({ start: 5, nonce: 12 })
    // Hot/cold profile. Renewing the same slot needs no admin key.
    w.dev.adminDevice = 'phone'
    delete w.dev.adminSeed
    await propose(w)
    const old = await usesOf(w.db, w.chain.id, w.address, w.tree.root)
    expect(old).toHaveLength(1)
    w.safe.nonce = 13
    const requests: SetupRequest[] = []
    const setup: SetupView = { id: '0x1234', chainId: w.chain.id, owner: w.owner.address, safe: w.address, status: 'waiting' }
    const url = w.relayer.url + '/setup'
    stubNetwork({
      handles: (u) => u.startsWith(url),
      async handle(u, init) {
        if (u === url) {
          requests.push(JSON.parse(String(init?.body)))
          if (requests.length === 1) throw new Error('lost response')
        }
        return json(setup)
      },
    }, w.chain, w.relayer, w.service)
    await expect(renew(w)).rejects.toThrow(/doesn’t answer/)
    expect((await view(w)).left).toBe(0)
    const trees = await treesFor(w.db, w.chain.id, w.address)
    expect(trees).toHaveLength(2)
    const next = trees[1]
    expect(next.start).toBe(13)
    expect(next.root).not.toBe(w.tree.root)
    expect(await signaturesOf(w.db, w.dev.publicKey)).toMatchObject([{ kind: 'tree-cert' }])
    w.safe.nonce = 14
    await expect(Promise.all([renew(w), renew(w)])).resolves.toEqual([setup, setup])
    expect(requests).toHaveLength(2)
    expect(requests[0]).toMatchObject({ safe: w.address, operations: [], chainId: w.chain.id })
    expect(requests[0].enroll).toMatch(/^0x[0-9a-f]+$/)
    expect(requests[0].safeCreation).toBeUndefined()
    expect(requests[1]).toEqual(requests[0])
    expect((await view(w)).tree?.id).toBe(w.tree.id)
    setup.status = 'included'
    Object.assign(w.owner.trees[0], { root: next.root, height: next.height, start: next.start })
    expect((await view(w)).left).toBe(511)
    await expect(renew(w)).rejects.toThrow(/changed/)
    await propose(w)
    expect(await usesOf(w.db, w.chain.id, w.address, next.root)).toMatchObject([{ keyIndex: 2, nonce: 14 }])
    expect(await usesOf(w.db, w.chain.id, w.address, w.tree.root)).toEqual(old)
    expect(await signaturesOf(w.db, w.dev.publicKey)).toHaveLength(1)
    expect(await treesFor(w.db, w.chain.id, w.address)).toHaveLength(2)
  })
})
