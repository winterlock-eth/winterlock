// A wallet's own words on screen (screens/own-words.tsx): shown, asked for, saved as checked; the
// other count until they are written down; and nothing of them left once the screen closes.
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { GuardedWords, OwnWords, type WordsSource } from '../src/screens/own-words'
import { WORD_TEXTS, setupSteps } from '../src/screens/recovery-words'
import { IDBFactory } from 'fake-indexeddb'
import { openDb } from '../src/lib/db'
import { createVault } from '../src/lib/vault'
import { WalletContext } from '../src/wallet-context'
import { DomEvent, MiniDocument, type MiniElement } from './mini-dom'

let doc: MiniDocument, root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/setup/start/create' })
  root = doc.body.appendChild(doc.createElement('div'))
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})
const q = (id: string) => root.querySelector(`[data-testid="${id}"]`)
const settled = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))
const press = async (id: string) => {
  await act(async () => q(id)!.click())
  await settled()
}
const shown = () => doc.querySelectorAll('.word-grid__word').map((w) => w.textContent)

/** Sample words that say their count and how often they were drawn. */
function source(over: Partial<WordsSource> = {}) {
  const s = { n: 24, drawn: 1, given: [] as string[][], saved: 0 }
  const src: WordsSource = {
    read: async () => {
      const words = Array.from({ length: s.n }, (_, i) => `d${s.drawn}n${s.n}x${i + 1}`)
      s.given.push(words)
      return { words, replaceable: true }
    },
    choose: async (n) => void ((s.n = n), s.drawn++),
    checked: async () => void s.saved++,
    ...over,
  }
  return { s, src }
}
const show = async (src: WordsSource, onDone = () => {}) => {
  await act(async () => render(h(OwnWords, { source: src, back: '/', steps: setupSteps, onDone }), root as never))
}
const answer = async (right: boolean) => {
  const at = q('word-check')!.getAttribute('data-position')
  const choices = doc.querySelectorAll('[data-testid="check-choice"]')
  await act(async () => choices.find((b) => b.textContent!.endsWith(`x${at}`) === right)!.click())
}

describe('Security’s words', () => {
  it('reads them only after the password, which a wrong one doesn’t pass, and offers no other count', async () => {
    const db = await openDb(new IDBFactory())
    await createVault(db, 'a long password', 1)
    const { src } = source()
    const read = vi.fn(src.read)
    await act(async () => render(h(WalletContext.Provider, { value: { env: { db } as never } }, h(GuardedWords, { source: { ...src, read }, backup: { words: 24, checked: false } })), root as never))
    const tryWith = async (password: string) => {
      const field = q('words-password')! as MiniElement & { value: string }
      field.value = password
      await act(async () => void root.querySelector('form')!.dispatchEvent(new DomEvent('submit', { bubbles: true })))
      await vi.waitFor(() => expect(q('error') ?? q('words-screen')).not.toBeNull())
      await settled()
      return field.value
    }
    expect(await tryWith('not the password')).toBe('')
    expect(q('error')!.textContent).toBe('That password is wrong.')
    expect(read).not.toHaveBeenCalled()
    await tryWith('a long password')
    await vi.waitFor(() => expect(shown()).toHaveLength(24))
    expect(q('word-swap')).toBeNull()
    db.close()
  })
})

describe('a wallet’s own words', () => {
  it('shows them, asks three, and goes on once the check is saved', async () => {
    const { s, src } = source()
    const done = vi.fn()
    await show(src, done)
    expect(shown()).toEqual(s.given[0])
    await press('words-written')
    expect(shown()).toEqual([])
    await answer(false)
    expect(q('error')!.textContent).toMatch(/^That isn’t word #\d+\. Look at your words again\.$/)
    await press('check-show-again')
    expect(shown()).toEqual(s.given[0])
    await press('words-written')
    for (let i = 0; i < 3; i++) await answer(true)
    expect([s.saved, done.mock.calls.length]).toEqual([0, 0])
    await press('words-next')
    expect([s.saved, done.mock.calls.length]).toEqual([1, 1])
  })

  it('a check that can’t be saved says so and stays', async () => {
    const done = vi.fn()
    const { src } = source({ checked: async () => { throw new Error('storage is full') } })
    await show(src, done)
    await press('words-written')
    for (let i = 0; i < 3; i++) await answer(true)
    await press('words-next')
    expect(q('error')!.textContent).toContain('storage is full')
    expect(done).not.toHaveBeenCalled()
  })

  it('another count says that its words are new; once written down no other count is offered', async () => {
    const { s, src } = source()
    await show(src)
    expect(q('words-fresh')).toBeNull()
    await press('word-swap')
    expect(shown()).toEqual(s.given[1])
    expect(s.given[1]).toHaveLength(12)
    expect(q('words-fresh')!.textContent).toBe(WORD_TEXTS.fresh)
    await press('words-written')
    await act(async () => root.querySelector('.screen-bar__back')!.click())
    expect(shown()).toEqual(s.given[1])
    expect(q('word-swap')).toBeNull()
    expect(s.drawn).toBe(2)
  })

  it('a count that couldn’t be changed: the words that still count, and why', async () => {
    const { s, src } = source({ choose: async () => { throw new Error('no answer') } })
    await show(src)
    await press('word-swap')
    expect(shown()).toEqual(s.given[1])
    expect(shown()).toHaveLength(24)
    expect(q('words-fresh')).toBeNull()
    expect(q('error')!.textContent).toContain('no answer')
  })

  it('empties what held the words when it closes, also words that come after', async () => {
    const { s, src } = source()
    await show(src)
    await act(() => render(null, root as never))
    expect(s.given[0].every((w) => w === '')).toBe(true)
    let give!: (v: { words: string[]; replaceable: boolean }) => void
    await show({ ...src, read: () => new Promise((r) => (give = r)) })
    await act(() => render(null, root as never))
    const late = ['late', 'words']
    await act(async () => give({ words: late, replaceable: true }))
    expect(late).toEqual(['', ''])
  })
})
