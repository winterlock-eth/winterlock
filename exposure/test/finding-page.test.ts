// The finding pages' script (src/page/finding.ts): kit.js loads there as a module, after the page
// is parsed, and then mounts nothing by itself, so the script does it. Without that a phone shows
// the header's whole menu, open, in place of its button.

import { afterEach, expect, it, vi } from 'vitest'

afterEach(() => vi.unstubAllGlobals())

it('mounts the design system’s parts, the header’s menu among them', async () => {
  const mountAll = vi.fn()
  vi.stubGlobal('window', { WLV: { mountAll }, addEventListener: vi.fn() })
  vi.stubGlobal('location', { hash: '' })
  vi.stubGlobal('document', { getElementById: () => null, querySelectorAll: () => [] })
  await import('../src/page/finding')
  expect(mountAll).toHaveBeenCalledOnce()
  expect(mountAll).toHaveBeenCalledWith()
})
