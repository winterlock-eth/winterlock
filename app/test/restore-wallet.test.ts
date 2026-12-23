// A wallet back from its typed words, on screen (screens/restore-wallet.tsx): the address before
// anything is written, refusals that repeat no word, and nothing of the words left behind.
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { getAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { type Found, type FoundState, WordsError } from '../src/lib/flat-owner'
import { passwordFirst } from '../src/screens/intro'
import { RESTORE_TEXTS as T, RestoreWallet, type Restorer } from '../src/screens/restore-wallet'
import { RESTORE_ROUTE } from '../src/screens/side-doors'
import { DomEvent, MiniDocument, type MiniElement } from './mini-dom'

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TYPED = 'secretone secrettwo secretthree'
const found = (state: FoundState): Found => ({ chain: 1, owner: SAFE, safe: SAFE, words: 24, state })
let root: MiniElement
beforeEach(() => {
  const doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '' })
  root = doc.body.appendChild(doc.createElement('div'))
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})
const q = (id: string) => root.querySelector(`[data-testid="${id}"]`)
const settled = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))
async function look(state: FoundState | WordsError) {
  const by = {
    find: vi.fn(async () => {
      if (state instanceof WordsError) throw state
      return found(state)
    }),
    restore: vi.fn(async () => {}),
    forget: vi.fn(),
  }
  const done = vi.fn()
  await act(async () => render(h(RestoreWallet, { by: by as Restorer, networks: false, networkName: () => 'Ethereum', onDone: done }), root as never))
  const field = q('restore-entry')! as MiniElement & { value: string }
  field.value = TYPED
  await act(async () => void root.querySelector('form')!.dispatchEvent(new DomEvent('submit', { bubbles: true })))
  await settled()
  return { by, done, field }
}

describe('restoring from recovery words', () => {
  it('asks for the lock first', () => {
    vi.stubEnv('DEV', true)
    expect(passwordFirst(RESTORE_ROUTE)).toBe(true)
  })

  it('shows the address found before anything is written, the field emptied, and says what happens to other browsers', async () => {
    const { by, field } = await look('live')
    expect(by.find.mock.calls[0]).toHaveLength(3)
    expect(q('wallet-safe')!.getAttribute('data-value')).toBe(SAFE)
    expect(root.textContent).toContain(T.others)
    expect(q('restore-go')).not.toBeNull()
    expect(by.restore).not.toHaveBeenCalled()
    expect(field.value).toBe('')
    await act(() => render(null, root as never))
    expect(by.forget).toHaveBeenCalledOnce()
  })

  it('a wallet that isn’t there yet: said, and Create it', async () => {
    const { by, done } = await look('absent')
    expect(root.textContent).toContain('These words have no wallet on Ethereum yet.')
    await act(async () => q('restore-create')!.click())
    await settled()
    expect([by.restore.mock.calls.length, done.mock.calls.length]).toEqual([1, 1])
  })

  it.each(['manager', 'safe', 'other'] as const)('%s: said, with no way to restore', async (state) => {
    const { by } = await look(state)
    expect(root.textContent).toContain(T.found[state].lead)
    expect([q('restore-go'), q('restore-create')]).toEqual([null, null])
    await act(async () => q('restore-again')!.click())
    expect(by.forget).toHaveBeenCalledOnce()
    expect((q('restore-entry') as unknown as { value?: string }).value ?? '').toBe('')
  })

  it.each([
    [new WordsError('count', 15), 'Recovery words are 12 or 24 words. You typed 15.'],
    [new WordsError('word', 3), 'Word #3 isn’t a recovery word. Check its spelling.'],
    [new WordsError('checksum'), 'These words don’t belong together. Check each word and their order.'],
  ])('refuses in plain words, repeating none', async (e, said) => {
    await look(e)
    expect(q('error')!.textContent).toBe(said)
    expect(root.textContent).not.toMatch(/secret/)
  })
})
