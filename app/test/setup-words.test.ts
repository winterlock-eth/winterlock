// The 12 words in this browser at setup (src/screens/setup.tsx, BrowserKey): an error stays with the
// stage it came up in (#119). The screen is rendered by calling it, its hooks kept from one render
// to the next; the member session runs the worker's operations in this process.

import { afterEach, describe, expect, it, vi } from 'vitest'
import { BrowserKey } from '../src/screens/setup'
import { ErrorLine } from '../src/ui'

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

vi.mock('../src/core/client', async (orig) => {
  const { memberOps } = await import('../src/core/ops')
  const { wasm } = await import('./helpers')
  return {
    ...(await orig<typeof import('../src/core/client')>()),
    memberSession: () => {
      const ops = memberOps(wasm)
      return {
        call: async (op: string, args?: unknown) => {
          if (session.fail && op === 'newAdminPhrase') throw new Error('No randomness here.')
          return ops[op](args ?? {}, () => {})
        },
        end: () => void ops.forget({}, () => {}),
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
/** an element's or a panel's test id */
const byId = (tree: unknown, id: string) => find(tree, (n) => n.props['data-testid'] === id || n.props.testid === id)
const errors = (tree: unknown) => find(tree, (n) => n.type === ErrorLine).flatMap((n) => (n.props.error ? [n.props.error as string] : []))
const click = (tree: unknown, id: string) => (byId(tree, id)[0].props.onClick as () => void)()

/** BrowserKey on a screen of its own: `draw` renders it again, as a state change would. */
function screen(props: Partial<Parameters<typeof BrowserKey>[0]> = {}) {
  hooks.unmount()
  hooks.mount()
  const all = { onRead: () => {}, ...props }
  return { draw: () => hooks.render(() => BrowserKey(all)) }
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
