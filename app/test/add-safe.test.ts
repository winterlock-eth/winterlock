// Add a Safe's screens in a page (screens/join.tsx; design/components.css, 55), over the play page's
// chain, relayer and service: the first screen, its search that failed never read as "None yet" and
// its field; then the Safe's own screen, its signers as the person's records name them.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { openDb } from '../src/lib/db'
import { JOIN_SAMPLE, seed } from '../src/play/states-join'
import { OWNER, type World, network, standIns } from '../src/play/world'
import { JoinPage, type JoinPort } from '../src/screens/join'
import { MiniDocument, type MiniElement } from './mini-dom'

let doc: MiniDocument
let root: MiniElement
const place = { hash: '' }

beforeEach(() => {
  doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', place)
  vi.stubGlobal('addEventListener', doc.addEventListener.bind(doc))
  vi.stubGlobal('removeEventListener', doc.removeEventListener.bind(doc))
  root = doc.body.appendChild(doc.createElement('div'))
})

afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
const words = (id: string) => q(id)?.textContent.replace(/\s+/g, ' ').trim()

async function until(done: () => unknown) {
  for (let i = 0; i < 300 && !done(); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
  expect(done(), 'shown').toBeTruthy()
}

/** The screen at `route` over the sample's records, with `port`. */
async function open(route: string, port: JoinPort = JOIN_SAMPLE, also?: (db: IDBDatabase, w: World) => Promise<unknown>) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await seed(db, w)
  await also?.(db, w)
  place.hash = `#${route}`
  const app = { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} } as AppState
  await act(() => render(h(AppContext.Provider, { value: app }, h(JoinPage, { p: route.split('/').filter(Boolean), owner: OWNER, port })), root as never))
  return { db, w }
}

describe('the Safes you sign for', () => {
  const finds = (find: NonNullable<JoinPort['find']>): JoinPort => ({ chain: JOIN_SAMPLE.chain, find })

  it('found: one line over them; none: “None yet”; a search that failed: why, and never “None yet”', async () => {
    await open('/join', finds(async () => JOIN_SAMPLE.found))
    await until(() => q('join-found'))
    expect(words('join-yours-lead')).toBe('Your Winterlock signer is on these.')
    expect(q('join-none')).toBeNull()
    await act(() => render(null, root as never))
    await open('/join', finds(async () => []))
    await until(() => q('join-none'))
    expect(words('join-none')).toContain('None yet.')
    expect([q('join-yours-lead'), q('error')]).toEqual([null, null])
    await act(() => render(null, root as never))
    await open('/join', finds(async () => Promise.reject(new Error('The relayer didn’t answer.'))))
    await until(() => q('error'))
    expect(words('error')).toBe('The relayer didn’t answer.')
    expect([q('join-none'), q('join-yours-lead')]).toEqual([null, null])
  })
})
