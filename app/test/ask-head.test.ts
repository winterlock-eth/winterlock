// Who asks, on top of every request's screen (#282): a site's transaction, message or connect shows
// the site as the site bar's row does (SiteHead, the browser's word for the page that asked); a
// dapp through WalletConnect the same row with its letter and its name, never an icon the browser
// has for the address it gives, and under it that nothing checks either. The head is called as a
// function and its tree walked, the components in it left uncalled.

import type { VNode } from 'preact'
import { describe, expect, it } from 'vitest'
import type { Ask } from '../src/lib/dapp-ext'
import { AskHead } from '../src/screens/dapp-ask'
import { SiteHead } from '../src/screens/site-bar'

type Node = VNode<Record<string, unknown>>
const nodes = (n: unknown): Node[] => {
  if (Array.isArray(n)) return n.flatMap(nodes)
  if (!n || typeof n !== 'object' || !('props' in n)) return []
  const v = n as Node
  return [v, ...nodes(v.props.children)]
}
const text = (n: unknown): string => (Array.isArray(n) ? n.map(text).join('') : typeof n === 'string' || typeof n === 'number' ? String(n) : n && typeof n === 'object' && 'props' in n ? text((n as VNode<{ children?: unknown }>).props.children) : '')
const byId = (tree: Node[], id: string) => tree.filter((n) => n.props['data-testid'] === id)

const SITE = 'https://app.example.org'
const ask = (want: Ask['want'], via?: Ask['via']): Ask => ({ origin: via ? via.url : SITE, tabId: via ? null : 7, via, id: 1, site: null, want, started: false, done: () => {}, fail: () => {} })
const tx: Ask['want'] = { kind: 'tx', call: { to: SITE as never, value: 0n, data: '0x', operation: 0 } as never }
const message: Ask['want'] = { kind: 'message', method: 'personal_sign', hash: `0x${'11'.repeat(32)}`, view: { text: 'Hello' } } as never
const connect: Ask['want'] = { kind: 'connect', chain: 11155111 }
const UNISWAP = { name: 'Uniswap Interface', url: 'https://app.uniswap.org', id: 1 }

describe('who asks, on top of a request', () => {
  it('a site’s transaction, message and connect: the site bar’s head with the request’s origin, the old origin row gone', () => {
    for (const want of [tx, message, connect]) {
      const tree = nodes(AskHead({ a: ask(want), more: 0 }))
      const heads = tree.filter((n) => n.type === SiteHead)
      expect(heads.map((n) => n.props.origin)).toEqual([SITE])
      expect(tree.some((n) => String(n.props.class ?? '').includes('origin-row__disc'))).toBe(false)
      expect(byId(tree, 'dapp-claim')).toEqual([])
    }
  })

  it('a dapp through WalletConnect: its letter and its name in the same row, its address under it and that nothing checks them; no icon from the browser', () => {
    for (const want of [connect, tx]) {
      const tree = nodes(AskHead({ a: ask(want, UNISWAP), more: 0 }))
      expect(tree.filter((n) => n.type === SiteHead)).toEqual([])
      const [row] = byId(tree, 'dapp-head')
      expect(row.props.class).toBe('site-bar__site')
      const inRow = nodes(row.props.children)
      expect(inRow.map((n) => n.props.class)).toEqual(['site-icon site-icon--letter', 'site-bar__host'])
      expect(inRow.some((n) => n.type === 'img')).toBe(false)
      expect(text(inRow[0])).toBe('U')
      expect(text(byId(tree, 'dapp-name')[0])).toBe('Uniswap Interface')
      expect(text(byId(tree, 'dapp-url')[0])).toBe('https://app.uniswap.org')
      expect(text(byId(tree, 'dapp-claim')[0])).toBe('Its name and address are what it says of itself: nothing checks them.')
    }
  })

  it('how many more wait, under the head, for a site and a dapp alike', () => {
    for (const a of [ask(tx), ask(tx, UNISWAP)]) {
      expect(text(AskHead({ a, more: 2 }))).toContain('2 more waiting after this one.')
      expect(text(AskHead({ a, more: 0 }))).not.toContain('more waiting')
    }
  })
})
