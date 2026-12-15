// The 12 words in this browser at setup (src/screens/setup.tsx, BrowserKey): an error stays with the
// stage it came up in (#119), and words made again on the same setup, after a reload or a closed
// panel, say that the set shown before is no longer valid, while the setup keeps nothing of the
// words but that note (#118). The screen is rendered by calling it, its hooks kept from one render
// to the next; the design catalog session uses distinct samples to simulate restarting.

import { afterEach, describe, expect, it, vi } from 'vitest'
import { setting } from '../src/lib/db'
import { BrowserKey, TEXTS, noteWordsShown, restartPending } from '../src/screens/setup'
import { ErrorLine } from '../src/ui'
import { freshDb } from './helpers'

/** Preact's hooks for one component at a time: its state, refs and effects kept between renders. */
const hooks = vi.hoisted(() => {
  let cells: unknown[] = []
  let at = 0
  let effects: (() => unknown)[] = []
  let cleanups: (() => void)[] = []
  return {
    /** a new screen: nothing kept */
    mount() {
      cells = []
      effects = []
      cleanups = []
    },
    /** one render, then the effects whose dependencies changed */
    render<T>(f: () => T): T {
      at = 0
      const out = f()
      const due = effects
      effects = []
      for (const e of due) {
        const c = e()
        if (typeof c === 'function') cleanups.push(c as () => void)
      }
      return out
    },
    unmount() {
      for (const c of cleanups) c()
      cleanups = []
    },
    useState(init: unknown) {
      const i = at++
      if (!(i in cells)) cells[i] = typeof init === 'function' ? (init as () => unknown)() : init
      return [cells[i], (v: unknown) => (cells[i] = typeof v === 'function' ? (v as (x: unknown) => unknown)(cells[i]) : v)]
    },
    useRef(current: unknown) {
      const i = at++
      if (!(i in cells)) cells[i] = { current }
      return cells[i]
    },
    useEffect(f: () => unknown, deps?: unknown[]) {
      const i = at++
      const before = cells[i] as unknown[] | undefined
      if (!(i in cells) || !deps || deps.some((d, j) => !Object.is(d, before![j]))) {
        cells[i] = deps
        effects.push(f)
      }
    },
  }
})

/** the member session: a failed make when `fail` is set */
const session = vi.hoisted(() => ({ fail: false }))

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: hooks.useState,
  useRef: hooks.useRef,
  useEffect: hooks.useEffect,
  useContext: () => undefined,
}))

// the app's state: the words' screen reads its env only to look up a signer on the chains
vi.mock('../src/app', async (orig) => ({
  ...(await orig<typeof import('../src/app')>()),
  useApp: () => ({ env: {} }),
}))

vi.mock('../src/play/core', async (orig) => {
  const actual = await orig<typeof import('../src/play/core')>()
  let sequence = 0
  return {
    ...actual,
    memberSession: () => {
      let words: string[] = []
      return {
        call: async (op: string, args: { position: number; answer: string }) => {
          if (op === 'checkWord') return words[args.position - 1] === args.answer
          if (op !== 'newAdminPhrase') throw new Error('Unexpected catalog operation ' + op)
          if (session.fail) throw new Error('No randomness here.')
          const start = sequence++ % actual.WORDS.length
          words = [...actual.WORDS.slice(start), ...actual.WORDS.slice(0, start)]
          return [...words]
        },
        end: () => { words = [] },
      }
    },
  }
})

afterEach(() => {
  hooks.unmount()
  session.fail = false
})

type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
/** an element's or a panel's test id */
const byId = (tree: unknown, id: string) => find(tree, (n) => n.props['data-testid'] === id || n.props.testid === id)
const errors = (tree: unknown) => find(tree, (n) => n.type === ErrorLine).flatMap((n) => (n.props.error ? [n.props.error as string] : []))
const click = (tree: unknown, id: string) => (byId(tree, id)[0].props.onClick as () => void)()

/** BrowserKey on a screen of its own: `draw` renders it again, as a state change would. */
function screen(props: Partial<Parameters<typeof BrowserKey>[0]> = {}) {
  hooks.unmount()
  hooks.mount()
  const all = { onRead: () => {}, noteShown: async () => false, ...props }
  return { draw: () => hooks.render(() => BrowserKey(all)) }
}

/** The words a new screen makes at once, from the welcome's choice, once they show. */
async function wordsShown(db: IDBDatabase) {
  const s = screen({ intent: 'create', noteShown: () => noteWordsShown(db) })
  const tree = await vi.waitFor(() => {
    const t = s.draw()
    expect(byId(t, 'admin-words')).toHaveLength(1)
    return t
  })
  return { tree, words: byId(tree, 'admin-words')[0].props['data-value'] as string, note: byId(tree, 'admin-words-new') }
}

describe('the 12 words in this browser: an error stays with its stage (#119)', () => {
  it('a failed make shows over the choice, and the form for words you have opens without it', async () => {
    session.fail = true
    const s = screen()
    click(s.draw(), 'browser-new')
    const failed = await vi.waitFor(() => {
      const t = s.draw()
      expect(errors(t)).toEqual(['No randomness here.'])
      return t
    })
    expect(byId(failed, 'browser-have')).toHaveLength(1)
    click(failed, 'browser-have')
    const form = s.draw()
    expect(byId(form, 'admin-phrase-input')).toHaveLength(1)
    expect(errors(form)).toEqual([])
  })
})

describe('the 12 words made again on the same setup (#118)', () => {
  it('the first set says nothing; a set made after a reload or a closed panel says the earlier one is no longer valid', async () => {
    const { db } = await freshDb()
    // the welcome's choice, then the words, made at once
    await restartPending(db, { adminDevice: 'browser', intent: 'create' })
    const first = await wordsShown(db)
    expect(first.note).toHaveLength(0)
    // the panel closed before the backup check, the same choice on the welcome again
    await restartPending(db, { adminDevice: 'browser', intent: 'create' })
    const again = await wordsShown(db)
    expect(again.words.split(' ')).toHaveLength(12)
    expect(again.words).not.toBe(first.words)
    expect(again.note).toHaveLength(1)
    expect(text(again.note[0])).toBe(TEXTS.wordsNew)
    // a reload at the words: the same again
    expect((await wordsShown(db)).note).toHaveLength(1)
  })

  it('the setup under way keeps that words were shown, and nothing of them', async () => {
    const { db } = await freshDb()
    await restartPending(db, { adminDevice: 'browser', intent: 'wallet' })
    await wordsShown(db)
    // the whole record: a flag, and no word, seed or key (a word such as "ten" is also part of
    // "intent", so the record is pinned whole rather than searched for the words)
    expect(await setting(db, 'adminSetup')).toEqual({ adminDevice: 'browser', intent: 'wallet', wordsShown: true })
  })

  it('the note lasts as long as the setup: through another choice and the words checked, not into the next setup', async () => {
    const { db } = await freshDb()
    // no setup under way (the words' own route): one is started with the note
    expect(await noteWordsShown(db)).toBe(false)
    expect(await setting(db, 'adminSetup')).toEqual({ adminDevice: 'browser', wordsShown: true })
    expect(await noteWordsShown(db)).toBe(true)
    // More options, a phone, then this browser again
    await restartPending(db, { adminDevice: 'phone' })
    await restartPending(db, { adminDevice: 'browser' })
    expect(await noteWordsShown(db)).toBe(true)
    // the words checked: their seed goes into the setup, and the pairing's Back makes new words
    await restartPending(db, { adminDevice: 'browser', intent: 'create', adminSeed: '0x00112233445566778899aabbccddeeff' })
    expect(await noteWordsShown(db)).toBe(true)
    // the setup ends at the pairing; the next one starts without it
    const { db: next } = await freshDb()
    await restartPending(next, { adminDevice: 'browser', intent: 'create' })
    expect(await noteWordsShown(next)).toBe(false)
  })

  it('the words shown again after a wrong pick are the same set: no note', async () => {
    const { db } = await freshDb()
    await restartPending(db, { adminDevice: 'browser', intent: 'create' })
    const s = screen({ intent: 'create', noteShown: () => noteWordsShown(db) })
    const shown = await vi.waitFor(() => {
      const t = s.draw()
      expect(byId(t, 'admin-words')).toHaveLength(1)
      return t
    })
    const words = byId(shown, 'admin-words')[0].props['data-value'] as string
    click(shown, 'admin-words-written')
    const check = s.draw()
    const q = byId(check, 'check-word-0')[0]
    const wrong = find(q, (n) => n.props['data-testid'] === 'check-choice').find((n) => n.props.value !== words.split(' ')[Number(q.props['data-position']) - 1])!
    ;(wrong.props.onClick as () => void)()
    const told = await vi.waitFor(() => {
      const t = s.draw()
      expect(byId(t, 'check-show-again')).toHaveLength(1)
      return t
    })
    click(told, 'check-show-again')
    const again = s.draw()
    expect(byId(again, 'admin-words')[0].props['data-value']).toBe(words)
    expect(byId(again, 'admin-words-new')).toHaveLength(0)
  })
})
