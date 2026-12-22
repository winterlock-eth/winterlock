// Receive (#195, Max's Q64; option D since Q302; screens/receive.tsx; design/components.css, 42
// and 49): the code, the address as Send names it with the copy icon beside it, then every network
// it works on, each its grey logo and name, and "Same address. Send only on these networks."; on one
// network "Send only on Sepolia."; the wallet on every network the build uses, a team Safe only
// where it was seen standing (lib/account-networks.ts, networksOf). The screens are called as
// functions and their trees walked, the screen's frame, the code and Copy left out. Then an address
// in blocks rendered in a page (test/mini-dom.ts) and copied by hand (#329): its characters alone.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { Fragment, type VNode, h, render } from 'preact'
import { getAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { NETWORKS_STAND_IN, keepSafeNetworks, networksOf } from '../src/lib/account-networks'
import { openDb } from '../src/lib/db'
import { soloSafe } from '../src/lib/solo'
import { Receive, ReceiveNetworks, TEXTS } from '../src/screens/receive'
import { ReceiveAddress } from '../src/screens/receive-address'
import { AddrBlocks, CopyButton, Qr, Screen, ScreenFoot, copyBare, selectWhole } from '../src/ui'
import { DomEvent, MiniDocument, type MiniNode, MiniText } from './mini-dom'

const OWNER = getAddress('0x00000000000000000000000000000000000000a1')
const WALLET = soloSafe(OWNER)
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const SEPOLIA = 11155111

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useId: () => 'id',
  useContext: () => ({ safeAccount: { owner: '0x00000000000000000000000000000000000000a1' }, env: {} }),
}))

afterEach(() => {
  NETWORKS_STAND_IN.length = 0
})

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (n.type === Screen) return { type: 'main', props: { ...n.props, children: expand(n.props.children) } }
  if (n.type === Qr || n.type === CopyButton) return n
  if (n.type === ScreenFoot) return { ...n, props: { ...n.props, children: expand(n.props.children) } }
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id

/** The build of mainnets the play page stands in: its chain as Ethereum, Arbitrum One and Base. */
const mainnets = () => NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161 }, { chain: 8453, as: 8453 })

describe('Receive’s networks', () => {
  it('several: a row of grey logos and names in the build’s order, then “Same address. Send only on these networks.”', () => {
    mainnets()
    const on = expand(ReceiveNetworks({ chains: [SEPOLIA, 42161, 8453] })) as Node
    expect(on.props).toMatchObject({ class: 'receive__on', 'data-testid': 'receive-networks', 'data-chains': `${SEPOLIA} 42161 8453` })
    const [list] = find(on, (n) => n.type === 'ul')
    expect(list.props).toMatchObject({ class: 'receive__networks receive__networks--quiet', role: 'list' })
    const items = find(list, (n) => n.type === 'li')
    expect(items.map(text)).toEqual(['Ethereum', 'Arbitrum One', 'Base'])
    // each its logo before its name, decoration, 16 px
    expect(items.map((li) => (kids(li)[0] as Node).props)).toMatchObject([1, 42161, 8453].map((c) => ({ class: 'net-logo', 'data-chain': String(c), 'aria-hidden': 'true', width: 16 })))
    const [line] = find(on, byTestid('receive-network'))
    expect([line.props.class, text(line)]).toEqual(['t-small t-muted', 'Same address. Send only on these networks.'])
  })

  it('one: its logo and name in the row, “Send only on Sepolia.”; a test network keeps its letter mark', () => {
    const on = expand(ReceiveNetworks({ chains: [SEPOLIA] })) as Node
    const items = find(on, (n) => n.type === 'li')
    expect(items.map(text)).toEqual(['Sepolia'])
    const [mark] = kids(items[0]) as Node[]
    expect([mark.type, mark.props.class]).toEqual(['span', 'net-mark net-mark--sepolia'])
    expect(text(find(on, byTestid('receive-network'))[0])).toBe('Send only on Sepolia.')
    NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 })
    const eth = expand(ReceiveNetworks({ chains: [SEPOLIA] })) as Node
    expect((kids(find(eth, (n) => n.type === 'li')[0])[0] as Node).props).toMatchObject({ class: 'net-logo', width: 16, 'data-chain': '1' })
    expect(text(find(eth, byTestid('receive-network'))[0])).toBe('Send only on Ethereum.')
  })

  it('the wallet (D, Q302): the code on the middle stage, the address as Send names it with the copy icon beside it, then every network the build uses; no Copy button', () => {
    mainnets()
    const tree = expand(Receive({ chain: SEPOLIA, safe: WALLET })) as Node
    const [section] = find(tree, classed('receive'))
    expect([section.props.class, section.props['aria-label']]).toEqual(['receive receive--d', 'Your Winterlock Wallet’s address'])
    expect((kids(section) as Node[]).map((k) => k.props.class)).toEqual(['receive__poster', 'addr-copy-row', 'receive__on'])
    // the code alone on the night ground (no bands of colour under it, Q289), 200 px
    const poster = kids(find(tree, classed('receive__poster'))[0]) as Node[]
    expect(poster.map((k) => [k.type, k.props.medium, k.props.small])).toEqual([[Qr, true, false]])
    // Send's named recipient (screens/send.tsx, the review): the 32 px picture with the # badge on
    // the member's own wallet, beside the name over the blocks
    const [row] = find(tree, classed('addr-copy-row'))
    const [picRow] = find(row, classed('addr-pic-row'))
    expect((kids(picRow) as Node[]).map((k) => k.props.class)).toEqual([expect.stringContaining('addr-pic'), 'to-recipient__main'])
    expect(find(picRow, byTestid('addr-pic'))[0].props['data-size']).toBe(32)
    expect(find(picRow, byTestid('addr-cue'))).toHaveLength(1)
    const [main] = find(picRow, classed('to-recipient__main'))
    expect((kids(main) as Node[]).map((k) => k.props['data-testid'])).toEqual(['receive-name', 'receive-address'])
    expect(find(main, byTestid('receive-name'))[0].props.class).toBe('to-recipient__name')
    expect(text(find(main, byTestid('receive-name'))[0])).toBe('Winterlock Wallet, signs with hash-based keys')
    expect(find(main, byTestid('receive-address'))[0].props).toMatchObject({ class: 'addr-blocks', 'data-value': WALLET, 'data-select': 'whole', onMouseDown: selectWhole, onCopy: copyBare })
    // the copy icon, the one thing that copies by itself
    const [button] = find(row, byTestid('receive-copy'))
    expect(button.props).toMatchObject({ type: 'button', class: 'menu-button addr-copy', 'aria-label': 'Copy address', title: 'Copy address', 'data-value': WALLET })
    expect(String(find(button, (n) => n.type === 'use')[0].props.href)).toMatch(/#addr-copy$/)
    expect(find(tree, (n) => n.type === CopyButton)).toEqual([])
    expect(find(tree, byTestid('receive-networks'))[0].props['data-chains']).toBe(`${SEPOLIA} 42161 8453`)
  })

  it('the move step: its line and fold first, the code on the small stage, the copy icon, then Go to your wallet', () => {
    mainnets()
    const tree = expand(Receive({ chain: SEPOLIA, safe: WALLET, move: true })) as Node
    expect(text(find(tree, byTestid('receive-move-why'))[0])).toBe(`${TEXTS.why}Your Winterlock Wallet’s address is fixed already, so it can receive them on Ethereum, Arbitrum One and Base now, before it exists.`)
    expect(find(tree, (n) => n.type === Qr).map((n) => [n.props.small, n.props.medium])).toEqual([[true, false]])
    expect(find(tree, byTestid('receive-copy'))).toHaveLength(1)
    expect(find(tree, (n) => n.type === CopyButton)).toEqual([])
    // in the screen's foot, its last part
    expect(kids(tree).at(-1)).toMatchObject({ type: ScreenFoot })
    expect(text(find(kids(tree).at(-1), byTestid('receive-done'))[0])).toBe('Go to your wallet')
    NETWORKS_STAND_IN.length = 0
    const one = expand(Receive({ chain: SEPOLIA, safe: WALLET, move: true })) as Node
    expect(text(find(one, byTestid('receive-move-why'))[0])).toMatch(/receive them on Sepolia now, before it exists\.$/)
  })

  it('a team Safe: “Safe” over its address, no # badge; nothing named until its networks are read, never the build’s others', () => {
    mainnets()
    const tree = expand(Receive({ chain: SEPOLIA, safe: SAFE })) as Node
    expect(text(find(tree, byTestid('receive-name'))[0])).toBe('Safe')
    expect(find(tree, byTestid('addr-cue'))).toEqual([])
    expect(find(tree, byTestid('receive-networks'))).toEqual([])
    expect(find(tree, byTestid('receive-address'))).toHaveLength(1)
  })

  it('the local wallet’s Receive (browser-wallet.tsx): the same, its one network named in the line alone', () => {
    const tree = expand(ReceiveAddress({ safe: WALLET, label: 'Your Winterlock Wallet', name: 'Winterlock Wallet', network: 'Local Anvil · chain 31337' })) as Node
    expect((kids(tree) as Node[]).map((k) => k.props.class)).toEqual(['receive__poster', 'addr-copy-row', 'receive__on'])
    expect(text(find(tree, byTestid('receive-name'))[0])).toBe('Winterlock Wallet')
    expect(find(tree, byTestid('addr-cue'))).toEqual([])
    expect(text(find(tree, byTestid('receive-network'))[0])).toBe('Send only on Local Anvil · chain 31337.')
  })
})

describe('the networks it names (networksOf)', () => {
  it('the wallet every network of the build; a team Safe the ones it is listed or was read standing on, in the build’s order', async () => {
    mainnets()
    const db = await openDb(new IDBFactory())
    expect(await networksOf(db, WALLET, OWNER, [SEPOLIA])).toEqual([SEPOLIA, 42161, 8453])
    // nothing kept: the network at hand alone
    expect(await networksOf(db, SAFE, OWNER, [SEPOLIA])).toEqual([SEPOLIA])
    await keepSafeNetworks(db, SAFE, [42161, 8453], [{ chain: 42161, threshold: 1, owners: [OWNER] }])
    expect(await networksOf(db, SAFE, OWNER, [SEPOLIA])).toEqual([SEPOLIA, 42161])
    // not on a network it wasn't seen on, even listed elsewhere
    expect(await networksOf(db, SAFE, OWNER, [SEPOLIA, 421614])).toEqual([SEPOLIA, 42161])
    // a network the build doesn't use: that one alone, as before
    expect(await networksOf(db, getAddress('0x00000000000000000000000000000000000000b2'), null, [1])).toEqual([1])
  })
})


describe('the design copy', () => {
  const CSS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8').replace(/\/\*[\s\S]*?\*\//g, '')
  const rule = (selector: string) => {
    const at = CSS.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return CSS.slice(at, CSS.indexOf('}', at))
  }

  it('the row wraps as words do, a network never broken, its names at the label size in the main ink, its logos grey', () => {
    expect(rule('.receive__networks')).toMatch(/flex-wrap: wrap/)
    expect(rule('.receive__networks > li')).toMatch(/white-space: nowrap/)
    expect(rule('.receive__networks--quiet > li')).toContain('font-size: var(--text-label);')
    expect(rule('.receive__networks--quiet > li')).toContain('color: var(--text-main);')
    expect(rule('.receive__networks--quiet :is(.net-logo, .net-mark)')).toContain('filter: grayscale(1);')
    expect(rule('.receive__on')).toContain('gap: var(--space-1);')
  })

  it('the code on the middle stage; no bands of colour under it (Q289)', () => {
    expect(rule('.qr-frame--medium .qr-frame__stage')).toContain('var(--qr-size-medium)')
    expect(CSS).not.toContain('.receive__strata')
  })

  it('the copy icon beside the address, under it where the two don’t fit', () => {
    expect(rule('.addr-copy-row')).toMatch(/flex-wrap: wrap/)
    // a name longer than the row wraps beside the picture, never off the left edge (#334)
    expect(rule('.addr-copy-row > :first-child')).toContain('flex: 1 1 auto;')
    expect(rule('.addr-copy-row > :first-child')).toContain('min-width: 0;')
    expect(rule('.to-recipient__name')).toContain('overflow-wrap: anywhere;')
  })
})

describe('an address in blocks copies whole (#329; AddrBlocks, design/components.css, 31)', () => {
  let doc: MiniDocument
  beforeEach(() => {
    doc = new MiniDocument()
    vi.stubGlobal('document', doc)
  })
  afterEach(() => {
    render(null, doc.body as never)
    vi.unstubAllGlobals()
  })

  /** The text nodes under a node, in the page's order. */
  const texts = (root: MiniNode): MiniText[] => (root instanceof MiniText ? [root] : root.childNodes.flatMap(texts))
  type Range = { startContainer: MiniNode; endContainer: MiniNode; toString(): string }
  /** A selection as a browser keeps it: from a character of one text node to one of another, or a
   * whole element (selectAllChildren); its range's string as Range.toString gives it, the text
   * nodes' characters with nothing between them. */
  function selecting() {
    let range: Range | null = null
    const select = {
      get rangeCount() {
        return range ? 1 : 0
      },
      getRangeAt: () => range,
      selectAllChildren(n: MiniNode) {
        range = { startContainer: n, endContainer: n, toString: () => n.textContent }
      },
      between(a: MiniText, from: number, b: MiniText, to: number) {
        const all = texts(doc.body)
        const [i, j] = [all.indexOf(a), all.indexOf(b)]
        const str = i === j ? a.data.slice(from, to) : a.data.slice(from) + all.slice(i + 1, j).map((t) => t.data).join('') + b.data.slice(0, to)
        range = { startContainer: a, endContainer: b, toString: () => str }
      },
    }
    vi.stubGlobal('window', { getSelection: () => select })
    return select
  }
  /** A copy by hand, fired where the selection starts: what goes on the clipboard, or null where
   * the browser's own copy runs. */
  function copy(at: MiniNode) {
    const data = new Map<string, string>()
    const e = new DomEvent('copy', { bubbles: true, cancelable: true, clipboardData: { setData: (k: string, v: string) => data.set(k, v) } })
    at.dispatchEvent(e)
    return e.defaultPrevented ? (data.get('text/plain') ?? '') : null
  }
  const show = (node: VNode<any>) => render(h(Fragment, null, h('p', { id: 'before' }, 'To'), node), doc.body as never)

  it('every address in blocks: a copy of some of its blocks gives their characters without line breaks, of all of them the address', () => {
    show(h(AddrBlocks, { value: WALLET }))
    const blocks = doc.querySelector('.addr-blocks')!
    expect(blocks.getAttribute('data-select')).toBeNull()
    const groups = doc.querySelectorAll('.addr-blocks__group')
    expect(groups).toHaveLength(10)
    const sel = selecting()
    // from the second character of the second block to the third of the fourth
    const [a, b] = [texts(groups[1])[0], texts(groups[3])[0]]
    sel.between(a, 1, b, 3)
    expect(copy(a.parentNode!)).toBe(WALLET.slice(7, 17))
    // all of it, by a drag over it
    const all = texts(blocks)
    sel.between(all[0], 0, all[all.length - 1], all[all.length - 1].data.length)
    expect(copy(all[0].parentNode!)).toBe(WALLET)
    // a double-click selects one block, as the browser does
    const down = new DomEvent('mousedown', { bubbles: true, cancelable: true, detail: 2 })
    groups[4].dispatchEvent(down)
    expect(down.defaultPrevented).toBe(false)
    // a selection reaching past the address copies as the browser copies it
    sel.between(texts(doc.querySelector('#before')!)[0], 0, b, 3)
    expect(copy(a.parentNode!)).toBeNull()
  })

  it('Receive’s (`whole`): a double- or triple-click on a block selects the whole address, which copies whole; a single click leaves the browser’s own', () => {
    show(h(AddrBlocks, { value: WALLET, whole: true }))
    const blocks = doc.querySelector('.addr-blocks')!
    expect(blocks.getAttribute('data-select')).toBe('whole')
    const sel = selecting()
    const block = doc.querySelectorAll('.addr-blocks__group')[4]
    for (const detail of [1, 2, 3]) {
      const down = new DomEvent('mousedown', { bubbles: true, cancelable: true, detail })
      block.dispatchEvent(down)
      expect(down.defaultPrevented, String(detail)).toBe(detail > 1)
    }
    expect(sel.getRangeAt()?.startContainer).toBe(blocks)
    expect(copy(block)).toBe(WALLET)
  })
})
