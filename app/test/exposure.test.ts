// The exposure check in the bar's menu, under "This Safe" (Max, Q401; lib/exposure.ts, screens/
// safe-home.tsx): what it says of each answer kept, an old one never read as current; kept for the
// Safe it was asked of alone, and gone with the wallet; and the way back from the check, to the
// screen it was opened from (lib/came-from.ts). Rendered in a page over the play page's chain.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext } from '../src/app'
import { cameFrom, wayBack } from '../src/lib/came-from'
import { openDb, wipe } from '../src/lib/db'
import { type ExposureAnswer, exposureStatus } from '../src/lib/exposure'
import { joinedSafes, updateSafe } from '../src/lib/safe-list'
import { STATES } from '../src/play/states'
import { JOIN_SAMPLE, REGULAR_FIVE_SAFE } from '../src/play/states-join'
import { CHAIN, OWNER, PROPOSER, SAFE, TEAMMATE, THIRD_OWNER, type World, network, standIns } from '../src/play/world'
import { CheckPage, checkRoute } from '../src/screens/check'
import { JoinPage, joinRoute } from '../src/screens/join'
import { SafeScreen } from '../src/screens/safe-home'
import { SafeSwitch } from '../src/screens/switcher'
import { HeaderExtra, Screen } from '../src/ui'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

let doc: MiniDocument
let root: MiniElement
const place = { hash: '', href: 'http://localhost/', origin: 'http://localhost' }
beforeEach(() => {
  doc = new MiniDocument()
  const window = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', place)
  vi.stubGlobal('addEventListener', window.addEventListener.bind(window))
  vi.stubGlobal('removeEventListener', window.removeEventListener.bind(window))
  place.hash = '#/'
  root = doc.body.appendChild(doc.createElement('div'))
})
afterEach(async () => {
  await leave()
  vi.unstubAllGlobals()
})

const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
const leave = () => act(() => render(null, root as never))
async function until(done: () => unknown) {
  for (let i = 0; i < 500 && !done(); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
  expect(done(), 'shown').toBeTruthy()
}
async function world(id: string): Promise<{ w: World; db: IDBDatabase }> {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed!(db, w)
  return { w, db }
}
const show = (db: IDBDatabase, w: World, screen: unknown) =>
  act(() => render(h(AppContext.Provider, { value: { env: { db, core: w.core }, safeAccount: { owner: OWNER }, reload: async () => {} } as never }, screen as never), root as never))
const kept = async (db: IDBDatabase) => (await joinedSafes(db)).map((s) => [s.safe, s.exposure?.verdict])

const NOW = new Date(2026, 11, 23, 14, 5).getTime()
const DAY = 24 * 60 * 60 * 1000
const owners = [PROPOSER.address, THIRD_OWNER]
const answer = (verdict: ExposureAnswer['verdict'], at = NOW): ExposureAnswer => ({ at, verdict, threshold: 2, owners, modules: 0 })
const same = { threshold: 2, owners: [...owners].reverse(), modules: 0 }

describe('its line', () => {
  it('says what was found, with the time today and the day before today; nothing checked, that', () => {
    expect(exposureStatus(undefined, same, NOW)).toEqual({ state: 'none', old: false, text: 'Not checked yet' })
    for (const [verdict, state, text] of [
      ['protected', 'protected', 'Protected'],
      ['not-protected', 'danger', 'Not protected'],
      ['cannot-tell', 'unknown', 'Can’t tell'],
    ] as const) {
      const s = exposureStatus(answer(verdict), same, NOW)
      expect([s.state, s.old]).toEqual([state, false])
      expect(s.text).toMatch(new RegExp(`^${text} · .*05`))
      const old = exposureStatus(answer(verdict, NOW - 3 * DAY), same, NOW)
      expect([old.old, old.text]).toEqual([true, `${verdict === 'protected' ? 'Was protected' : text} · Dec 20`])
    }
    expect(exposureStatus(answer('not-protected', NOW - 365 * DAY), same, NOW).text).toBe('Not protected · Dec 23, 2025')
  })

  it('“Protected” only for today’s answer about the Safe as it is read now', () => {
    const p = answer('protected')
    expect(exposureStatus(p, same, NOW).state).toBe('protected')
    // not read, its modules not read, a clock set back since: old
    for (const s of [exposureStatus(p, null, NOW), exposureStatus(p, { ...same, modules: undefined }, NOW), exposureStatus(p, same, NOW - 1)]) {
      expect([s.state, s.old]).toEqual(['unknown', true])
      expect(s.text).toMatch(/^Was protected · /)
    }
    // another signer, one more, the threshold, a module: the Safe isn't the one checked
    for (const now of [{ ...same, owners: [PROPOSER.address, TEAMMATE] }, { ...same, owners: [...owners, TEAMMATE] }, { ...same, threshold: 1 }, { ...same, modules: 1 }]) {
      const s = exposureStatus(p, now, NOW)
      expect([s.state, s.old]).toEqual(['unknown', true])
      expect(s.text).toMatch(/^Safe changed since /)
    }
  })
})

describe('what is kept', () => {
  it('nothing is checked until asked; then the answer is the Safe’s own in the list, and goes with the wallet', async () => {
    const { w, db } = await world('exposure-none')
    await show(db, w, h(SafeScreen, { chain: CHAIN, safe: REGULAR_FIVE_SAFE }))
    await until(() => q('bar-menu-button') && q('token-row'))
    await act(() => q('bar-menu-button')!.click())
    expect(q('menu-exposure-status')!.textContent).toBe('Not checked yet')
    expect((await kept(db)).map(([, v]) => v)).toEqual(expect.not.arrayContaining(['not-protected', 'protected', 'cannot-tell']))
    // the check, opened from there
    place.hash = checkRoute(CHAIN, REGULAR_FIVE_SAFE)
    await show(db, w, h(CheckPage, { p: ['check', String(CHAIN), REGULAR_FIVE_SAFE], owner: OWNER, port: JOIN_SAMPLE }))
    await until(() => q('check-move'))
    await vi.waitFor(async () => expect(Object.fromEntries(await kept(db))).toMatchObject({ [REGULAR_FIVE_SAFE]: 'not-protected', [SAFE]: undefined }), { timeout: 5000 })
    // a Safe that isn't in the list is not kept
    const before = await joinedSafes(db)
    await updateSafe(db, CHAIN, TEAMMATE, { exposure: answer('protected') })
    expect(await joinedSafes(db)).toEqual(before)
    // back Home, its menu says it
    await show(db, w, h(SafeScreen, { chain: CHAIN, safe: REGULAR_FIVE_SAFE }))
    await until(() => q('bar-menu-button') && q('token-row'))
    await act(() => q('bar-menu-button')!.click())
    await until(() => q('menu-exposure-mark')?.getAttribute('data-state') === 'danger' && !q('menu-exposure-mark')!.getAttribute('data-old'))
    expect(q('menu-exposure-status')!.textContent).toMatch(/^Not protected · /)
    await wipe(db)
    expect(await joinedSafes(db)).toEqual([])
  })

  it('a Safe added keeps what its check just said', async () => {
    const { w, db } = await world('watch-1')
    await show(db, w, h(JoinPage, { p: ['join', String(CHAIN), REGULAR_FIVE_SAFE], owner: OWNER, port: JOIN_SAMPLE }))
    await until(() => q('join-watch') && q('join-name'))
    const name = q('join-name')! as MiniElement & { value: string }
    name.value = 'Treasury'
    await act(() => void name.dispatchEvent(new DomEvent('input', { bubbles: true })))
    await act(() => q('join-watch')!.click())
    await vi.waitFor(async () => expect(Object.fromEntries(await kept(db))).toMatchObject({ [REGULAR_FIVE_SAFE]: 'not-protected' }), { timeout: 5000 })
  })
})

describe('the way back from the check', () => {
  /** The check opened, and where its back control leads. */
  const checked = async (db: IDBDatabase, w: World, safe = REGULAR_FIVE_SAFE) => {
    place.hash = `#${checkRoute(CHAIN, safe)}`
    await show(db, w, h(CheckPage, { p: ['check', String(CHAIN), safe], owner: OWNER, port: JOIN_SAMPLE }))
    return doc.querySelector('a')!.getAttribute('href')
  }

  it('from the menu: the Safe’s Home, never the address field', async () => {
    const { w, db } = await world('exposure-none')
    place.hash = `#/safe/${CHAIN}/${REGULAR_FIVE_SAFE}`
    await show(db, w, h(SafeScreen, { chain: CHAIN, safe: REGULAR_FIVE_SAFE }))
    await until(() => q('bar-menu-button'))
    await act(() => q('bar-menu-button')!.click())
    await act(() => q('menu-exposure')!.click())
    expect(await checked(db, w)).toBe(`#/safe/${CHAIN}/${REGULAR_FIVE_SAFE}`)
  })

  it('from the account menu’s three dots: the screen under it', async () => {
    const { w, db } = await world('exposure-none')
    const under = `#/safe/${CHAIN}/${REGULAR_FIVE_SAFE}/activity`
    place.hash = under
    await show(db, w, h(HeaderExtra.Provider, { value: h(SafeSwitch, null) }, h(Screen, { title: 'Activity', children: null })))
    await until(() => q('safe-switch')?.getAttribute('data-safe'))
    await act(() => q('safe-switch')!.click())
    await until(() => q('safe-more'))
    await act(() => q('safe-more')!.click())
    await until(() => q('safe-exposure'))
    await act(() => q('safe-exposure')!.click())
    expect(await checked(db, w)).toBe(under)
  })

  it('typed in Check: its field; and a Safe added from a check goes back to the check', async () => {
    const { w, db } = await world('check-safe-added')
    await show(db, w, h(CheckPage, { p: ['check'], owner: OWNER, port: JOIN_SAMPLE }))
    expect(await checked(db, w, SAFE)).toBe('#/check')
    const from = checkRoute(CHAIN, SAFE)
    await until(() => q('move-open'))
    await act(() => q('move-open')!.click())
    expect(wayBack('join')).toBe(from)
    place.hash = `#${joinRoute(CHAIN, SAFE)}`
    await show(db, w, h(JoinPage, { p: ['join', String(CHAIN), SAFE], owner: OWNER, port: JOIN_SAMPLE }))
    expect(doc.querySelector('a')!.getAttribute('href')).toBe(`#${from}`)
    // from Add a Safe itself: its field
    await show(db, w, h(JoinPage, { p: ['join'], owner: OWNER, port: JOIN_SAMPLE }))
    expect(wayBack('join')).toBe('/join')
    cameFrom('check', '/')
  })
})
