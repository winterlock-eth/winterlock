// The setup's steps on the play page and its last screen (screens/setup-review.tsx): the address,
// what alone restores the wallet, and Start as one press, with no passkey asked for.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { openDb } from '../src/lib/db'
import { passkey, setPasskey } from '../src/lib/passkey'
import { vaultView } from '../src/lib/vault'
import { SETUP_STEP, SetupSteps } from '../src/play/setup-steps'
import { SITE_ASK, STATES } from '../src/play/states'
import { SETUP_STEP_STATES } from '../src/play/states-setup-steps'
import { WALLET, network, standIns } from '../src/play/world'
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
  SETUP_STEP.at = null
  SITE_ASK.ask = null
})

const q = (id: string) => root.querySelector(`[data-testid="${id}"]`)
async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await SETUP_STEP_STATES.find((s) => s.id === id)!.seed!(db, w)
  return db
}
async function show(id: string) {
  const db = await seeded(id)
  await act(() => render(h(WalletContext.Provider, { value: { env: { db } as never } }, h(ScreenDb.Provider, { value: db }, h(SetupSteps, { key: id, at: SETUP_STEP.at! }))), root as never))
  return db
}

describe('creating a wallet: its last screen', () => {
  it('each state is in the catalog once, with a label of its own', () => {
    expect(new Set(SETUP_STEP_STATES.map((s) => s.label)).size).toBe(SETUP_STEP_STATES.length)
    for (const s of SETUP_STEP_STATES) expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
  })

  for (const lock of ['password', 'passkey'])
    it(`with a ${lock}: the address, the words alone restore it, nothing of a network, and Start pressed once`, async () => {
      await show(`setup-last-${lock}`)
      expect(q('wallet-safe')!.getAttribute('data-value')).toBe(WALLET)
      expect(q('setup-words-only')!.textContent).toBe('Only your 24 words can restore this wallet.Lose them and this browser’s data, and it’s gone.')
      expect(q('wallet-setup')!.textContent!.split('This will be your wallet’s address.')[1]).not.toMatch(/owner|test funds|sepolia|no backup|left today/i)
      const start = q('wallet-confirm')!
      expect([start.textContent, start.getAttribute('data-confirm')]).toEqual(['Start', null])
      await act(async () => start.click())
      expect(location.hash).toBe('/')
    })

  it('says why where no wallet can be made today, or a Start failed, and Start stays', async () => {
    await show('setup-last-closed-password')
    expect(q('setup-closed')!.textContent).toContain('used up')
    expect(q('wallet-confirm')!.hasAttribute('disabled')).toBe(false)
    await show('setup-last-failed-password')
    expect(q('error')!.textContent).toContain('couldn’t send your setup')
    expect(q('wallet-confirm')!.hasAttribute('disabled')).toBe(false)
  })

  it('a passkey’s states have a passkey as the vault’s own lock', async () => {
    expect(vaultView(await seeded('passkey-to-password')).passkey).toBe(true)
    for (const [id, answers] of [['passkey-message', true], ['passkey-message-closed', false]] as const) {
      const db = await seeded(id)
      expect(await passkey().confirm(db), id).toBe(answers)
    }
  })
})
