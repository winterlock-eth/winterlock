// The way back to Home through "/" (Settings, Receive, a token's page; router.tsx, Home): the Safe
// chosen last, as this page kept it for the signer (lib/last-known.ts), from the first frame, never
// "Opening…", and read again. The kept choice follows a Safe chosen in the same moment, goes with a
// Safe that leaves the list or a profile deleted, and is never another signer's. A Safe's Home
// itself is a stand-in here: what it shows is test/loading-placeholders.test.ts's.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { type Address, getAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext } from '../src/app'
import { enabledChains } from '../src/lib/chains'
import { chooseSafe } from '../src/lib/current'
import { openDb, putSetting } from '../src/lib/db'
import { chosenKey, dropChosen, forgetKnown, lastKnown } from '../src/lib/last-known'
import { addSafe, joinedSafes } from '../src/lib/safe-list'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

vi.mock('../src/screens/safe-home', async (orig) => ({
  ...(await orig<typeof import('../src/screens/safe-home')>()),
  SafeScreen: (p: { chain: number; safe: string }) => h('p', { 'data-testid': 'safe-home', 'data-safe': p.safe }),
}))

const { Home } = await import('../src/screens/router')
const { WaitsForYouContext } = await import('../src/screens/switcher')

const OWNER = getAddress('0x00000000000000000000000000000000000000a1')
const OTHER = getAddress('0x00000000000000000000000000000000000000b2')
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const SECOND = getAddress('0x5afe00000000000000000000000000000000beef')
const CHAIN = enabledChains()[0].id

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/', href: 'http://localhost/', origin: 'http://localhost' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.body.appendChild(doc.createElement('div'))
  forgetKnown()
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

const settle = async () => {
  for (let i = 0; i < 10; i++) await act(() => new Promise<void>((r) => setTimeout(r, 0)))
}

/** Home's first frame for `owner`: what it shows before any read comes back. */
function firstFrame(db: IDBDatabase, owner: Address = OWNER) {
  // synchronous: the effects run, the reads they start not back yet
  act(() => render(null, root as never))
  act(() => render(h(AppContext.Provider, { value: { env: { db }, safeAccount: { owner }, reload: async () => {} } as never }, h(Home, null)), root as never))
  return shown()
}

/** "Opening…", or the address of the Safe whose Home shows. */
const shown = () => doc.querySelector('[data-testid="safe-home"]')?.getAttribute('data-safe') ?? (doc.body.textContent?.includes('Opening…') ? 'Opening…' : '?')

async function member() {
  const db = await openDb(new IDBFactory())
  await addSafe(db, CHAIN, SAFE)
  await addSafe(db, CHAIN, SECOND)
  await chooseSafe(db, CHAIN, SAFE)
  return db
}

describe('Home on the way back through “/”', () => {
  it('the first open reads the choice (“Opening…”); every way back after it opens the Safe at once, and reads it again', async () => {
    const db = await member()
    expect(firstFrame(db)).toBe('Opening…')
    await settle()
    expect(shown()).toBe(SAFE)
    expect(lastKnown(chosenKey(db, OWNER))).toEqual({ chain: CHAIN, safe: SAFE })
    // Settings → Home: back="/" mounts Home afresh
    expect(firstFrame(db)).toBe(SAFE)
    await settle()
    expect(shown()).toBe(SAFE)
  })

  it('a count over the network, as the wallet reads its team Safes’, never holds the first open', async () => {
    const db = await member()
    // a relayer that doesn't answer
    const count = () => new Promise<ReadonlyMap<string, number>>(() => {})
    act(() =>
      render(
        h(AppContext.Provider, { value: { env: { db }, safeAccount: { owner: OWNER }, reload: async () => {} } as never }, h(WaitsForYouContext.Provider, { value: count }, h(Home, null))),
        root as never,
      ),
    )
    expect(shown()).toBe('Opening…')
    await settle()
    expect(shown()).toBe(SAFE)
  })

  it('a Safe chosen: the kept choice is it in the same moment, before the choice is written', async () => {
    const db = await member()
    firstFrame(db)
    await settle()
    const choosing = chooseSafe(db, CHAIN, SECOND)
    expect(lastKnown(chosenKey(db, OWNER))).toEqual({ chain: CHAIN, safe: SECOND })
    expect(firstFrame(db)).toBe(SECOND)
    await choosing
    await settle()
    expect(shown()).toBe(SECOND)
  })

  it('read again: a choice another window made shows once read, and is kept', async () => {
    const db = await member()
    firstFrame(db)
    await settle()
    await putSetting(db, 'currentSafe', { chain: CHAIN, safe: SECOND })
    expect(firstFrame(db)).toBe(SAFE)
    await settle()
    expect(shown()).toBe(SECOND)
    expect(lastKnown(chosenKey(db, OWNER))).toEqual({ chain: CHAIN, safe: SECOND })
  })

  it('a Safe that leaves the list takes its kept choice with it, in the same moment', async () => {
    const db = await member()
    firstFrame(db)
    await settle()
    // the list as a change leaves it, without the chosen Safe (safe-list.ts, editSafes)
    const list = await joinedSafes(db)
    dropChosen(db, (c) => list.filter((s) => s.safe !== SAFE).some((s) => s.chain === c.chain && s.safe === c.safe))
    expect(lastKnown(chosenKey(db, OWNER))).toBeUndefined()
    expect(firstFrame(db)).toBe('Opening…')
  })

  it('a list change that keeps the chosen Safe keeps its choice (a Safe renamed or added)', async () => {
    const db = await member()
    firstFrame(db)
    await settle()
    await addSafe(db, CHAIN, getAddress('0x5afe00000000000000000000000000000000f00d'))
    expect(lastKnown(chosenKey(db, OWNER))).toEqual({ chain: CHAIN, safe: SAFE })
  })

  it('the profile deleted (Forgot password): nothing kept', async () => {
    const db = await member()
    firstFrame(db)
    await settle()
    const { deleteEverything } = await import('../src/lib/vault')
    await deleteEverything(db).catch(() => {})
    expect(lastKnown(chosenKey(db, OWNER))).toBeUndefined()
  })

  it('another signer or wallet in this page never opens the last one’s choice: “Opening…” until its own is read', async () => {
    const db = await member()
    firstFrame(db)
    await settle()
    expect(firstFrame(db, OTHER)).toBe('Opening…')
    await settle()
    expect(shown()).toBe(SAFE)
    expect(lastKnown(chosenKey(db, OTHER))).toEqual({ chain: CHAIN, safe: SAFE })
  })
})
