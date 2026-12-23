// One format for an address (ui.tsx, AddrFull and AddrCopy; design/components.css, 31; Max, 23 Dec):
// its picture, whose it is, the address whole in blocks and the copy icon beside it, or the short
// address with its icon as one button. Rendered in a page (test/mini-dom.ts); the icon copies the
// whole checksummed address whatever case it was given in.

import { readFileSync, readdirSync } from 'node:fs'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { getAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { Addr, AddrCopy, AddrFull } from '../src/ui'
import { MiniDocument, type MiniElement } from './mini-dom'

const LOWER = '0xd8da6bf26964af9d7eed9e03e53415d37aa96045'
const WHOLE = getAddress(LOWER)

let root: MiniElement
const writeText = vi.fn(async () => {})
beforeEach(() => {
  const doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  vi.stubGlobal('window', { document: doc })
  vi.stubGlobal('navigator', { clipboard: { writeText } })
  writeText.mockClear()
  root = doc.createElement('div')
})
afterEach(() => {
  render(null, root as never)
  vi.unstubAllGlobals()
})
const show = (n: unknown) => act(() => render(n as never, root as never))
const icon = () => root.querySelector('[data-testid="addr-copy"]') as MiniElement

describe('an address', () => {
  it('whole: its picture, whose it is, the blocks, then the icon, which copies it whole and checksummed', async () => {
    await show(h(AddrFull, { value: LOWER, label: 'To', name: 'bob.eth' }))
    expect(root.querySelector('[data-testid="addr-pic"]')).not.toBeNull()
    expect(root.textContent).toContain('Tobob.eth')
    expect(root.querySelector('.addr-blocks')!.textContent).toBe(WHOLE)
    expect(icon().getAttribute('aria-label')).toBe('Copy address')
    await act(() => icon().click())
    expect(writeText).toHaveBeenCalledWith(WHOLE)
  })

  it('without its picture where the picture stands right by it already', async () => {
    await show(h(AddrFull, { value: LOWER, picture: false }))
    expect(root.querySelector('[data-testid="addr-pic"]')).toBeNull()
    expect(root.querySelector('.addr-blocks')!.textContent).toBe(WHOLE)
  })

  it('short: one button, the whole address copied', async () => {
    await show(h(AddrCopy, { value: LOWER }))
    expect(icon().textContent).toContain(`${WHOLE.slice(0, 8)}…${WHOLE.slice(-6)}`)
    await act(() => icon().click())
    expect(writeText).toHaveBeenCalledWith(WHOLE)
  })

  it('Addr shows an address whole and a hash short, the hash copied whole', async () => {
    const hash = `0x${'ab'.repeat(32)}`
    await show(h(Addr, { value: LOWER, label: 'From' }))
    expect(root.querySelector('.addr-blocks')!.textContent).toBe(WHOLE)
    await show(h(Addr, { value: hash, label: 'Transaction hash' }))
    expect(root.querySelector('.addr-blocks')).toBeNull()
    await act(() => (root.querySelector('button') as MiniElement).click())
    expect(writeText).toHaveBeenCalledWith(hash)
  })
})

it('no screen draws a whole address as bare code, or lays out picture and blocks by itself', () => {
  // the two whose review is drawn by its own row still (Send's review, a site's review)
  const own = ['send.tsx', 'flat-site-review.tsx']
  const dir = new URL('../src/screens/', import.meta.url)
  for (const f of readdirSync(dir)) {
    if (!f.endsWith('.tsx') || own.includes(f)) continue
    const s = readFileSync(new URL(f, dir), 'utf8')
    expect(s, f).not.toMatch(/addr-pic-row|addr-copy-row/)
    expect(s, f).not.toMatch(/<code>\{(?:\w+\.)?(?:module|guard|moduleGuard|handler|fallbackHandler|token)\}<\/code>/)
  }
})
