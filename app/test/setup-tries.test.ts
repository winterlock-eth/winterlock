// The last screen before a wallet is made: the options the play page shows for it
// (play/setup-tries.tsx), each keeping the network, "Test funds only" and the warning that there is
// no backup, for the lock the wallet has; and what they leave out, in the wallet's Details.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { openDb } from '../src/lib/db'
import { passkey, setPasskey } from '../src/lib/passkey'
import { vaultView } from '../src/lib/vault'
import { SETUP_TRY, SetupTry } from '../src/play/setup-tries'
import { SITE_ASK, STATES } from '../src/play/states'
import { SETUP_TRY_STATES } from '../src/play/states-setup-tries'
import { OWNER, WALLET, network, standIns } from '../src/play/world'
import { WalletContext } from '../src/wallet-context'
import { ScreenDb } from '../src/ui'
import { MiniDocument, type MiniElement } from './mini-dom'

const real = passkey()
let root: MiniElement
beforeEach(() => {
  const doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/setup/review' })
  root = doc.body.appendChild(doc.createElement('div'))
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
  setPasskey(real)
  SETUP_TRY.look = null
  SITE_ASK.ask = null
})

const q = (id: string) => root.querySelector(`[data-testid="${id}"]`)
async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await SETUP_TRY_STATES.find((s) => s.id === id)!.seed!(db, w)
  return db
}
async function show(id: string) {
  const db = await seeded(id)
  await act(() => render(h(WalletContext.Provider, { value: { env: { db } as never } }, h(ScreenDb.Provider, { value: db }, h(SetupTry, { look: SETUP_TRY.look! }))), root as never))
  return db
}

describe('creating a wallet: the options', () => {
  it('each state is in the catalog once, with a label of its own', () => {
    expect(new Set(SETUP_TRY_STATES.map((s) => s.label)).size).toBe(SETUP_TRY_STATES.length)
    for (const s of SETUP_TRY_STATES) expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
  })

  for (const lock of ['password', 'passkey'])
    it(`with a ${lock}: the network, test funds only and no backup in each, and never “owner”`, async () => {
      for (const look of ['address', 'none', 'details']) {
        await show(`try-create-${look}-${lock}`)
        expect(q('setup-network')!.textContent, look).toBe('Ethereum Sepolia · Test funds only')
        expect(q('setup-no-backup')!.textContent, look).toBe(`There is no backupIf you lose your ${lock} or delete this browser’s data, you lose this wallet and everything in it.`)
        expect(q('wallet-setup')!.textContent, look).not.toMatch(/owner/i)
        expect(q('wallet-confirm')!.getAttribute('data-confirm'), look).toBe(lock === 'passkey' ? 'passkey' : null)
        expect(q('wallet-safe')?.getAttribute('data-value'), look).toBe(look === 'none' ? undefined : WALLET)
        expect(q('wallet-owner')?.getAttribute('data-value'), look).toBe(look === 'details' ? OWNER : undefined)
        await act(() => render(null, root as never))
      }
    }, 30_000)

  it('the wallet’s own screen keeps its words until one is picked, and takes none from the play page', async () => {
    await show('create-shipped-passkey')
    expect(q('wallet-setup')!.textContent).toContain('This creates a Safe with one owner.')
    expect(q('wallet-setup')!.textContent).toContain('No backup. Losing the passkey')
    for (const f of ['browser-wallet', 'setup-review']) expect(readFileSync(new URL(`../src/screens/${f}.tsx`, import.meta.url), 'utf8')).not.toMatch(/from '[^']*play\//)
  })

  it('a passkey’s states have a passkey as the vault’s own lock', async () => {
    expect(vaultView(await seeded('passkey-to-password')).passkey).toBe(true)
    for (const [id, answers] of [['passkey-message', true], ['passkey-message-closed', false]] as const) {
      const db = await seeded(id)
      expect(await passkey().confirm(db), id).toBe(answers)
    }
  })
})
