// The rendered result (src/page/result.ts), exercised in node with a minimal DOM stub.

import { readFileSync } from 'node:fs'
import { toHex } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { CHAINS, type Chain, chainByShortName, checkSafe } from '../src/lib'
import { renderResult } from '../src/page/result'
import { FakeChain, addr } from './fake'

interface FakeEl {
  tag: string
  attrs: Record<string, string>
  children: (FakeEl | string)[]
  style: { setProperty: (k: string, v: string) => void }
  setAttribute: (k: string, v: string) => void
  getAttribute: (k: string) => string | undefined
  append: (...nodes: (FakeEl | string)[]) => void
  addEventListener: () => void
  classList: { add: () => void; remove: () => void }
  textContent: string
}

function makeEl(tag: string): FakeEl {
  const el: FakeEl = {
    tag: tag.toLowerCase(),
    attrs: {},
    children: [],
    style: { setProperty: () => {} },
    setAttribute(k, v) {
      this.attrs[k] = v
    },
    getAttribute(k) {
      return this.attrs[k]
    },
    append(...nodes) {
      this.children.push(...nodes)
    },
    addEventListener() {},
    classList: { add: () => {}, remove: () => {} },
    get textContent() {
      return this.children.map((c) => (typeof c === 'string' ? c : c.textContent)).join('')
    },
  }
  return el
}

function walk(nodes: (FakeEl | string)[], fn: (el: FakeEl) => void) {
  for (const n of nodes) {
    if (typeof n === 'string') continue
    fn(n)
    walk(n.children, fn)
  }
}

function findAll(nodes: (FakeEl | string)[], pred: (el: FakeEl) => boolean): FakeEl[] {
  const out: FakeEl[] = []
  walk(nodes, (el) => {
    if (pred(el)) out.push(el)
  })
  return out
}

function textOf(nodes: (FakeEl | string)[]): string {
  return nodes.map((n) => (typeof n === 'string' ? n : n.textContent)).join(' ')
}

function checkWording(text: string) {
  expect(text.replace(/Safe’s|Safes?\b/g, '')).not.toMatch(/\bsafe\b|\bsecure\b|quantum-proof|quantum-safe/i)
  expect(text).not.toMatch(/\bscore\b|\d+\s*%|\byears?\b|\bnow\b|\burgent|never signed/i)
}

beforeEach(() => {
  vi.stubGlobal('document', {
    createElement: (tag: string) => makeEl(tag),
    createElementNS: (_ns: string, tag: string) => makeEl(tag),
    getElementById: () => null,
  })
})

afterEach(() => vi.unstubAllGlobals())

async function buildSafe(chain: Chain, opts: { owners: 'exposed' | 'hash-based'; modules?: number }) {
  const fake = new FakeChain(chain.id)
  const owner =
    opts.owners === 'exposed'
      ? fake.key(addr('exposed-owner'), 1)
      : fake.standard(addr('pq-owner'), { key: toHex(1, { size: 32 }), verifier: addr('verifier') })
  const safe = fake.safe(addr('safe'), {
    owners: [owner],
    threshold: 1,
    modules: Array.from({ length: opts.modules ?? 0 }, (_, i) => addr(`module-${i}`)),
  })
  const report = await checkSafe(safe, { client: fake.client(), chainId: chain.id, service: null, blockNumber: 100n })
  return { kind: 'safe' as const, report }
}

describe('Watch this Safe', () => {
  it('matches the networks listed on watch/index.html', () => {
    const watchHtml = readFileSync(new URL('../../watch/index.html', import.meta.url), 'utf8')
    const watched = CHAINS.filter((c) => c.watched)
    expect(watched.map((c) => c.name)).toEqual(['Ethereum', 'Gnosis'])
    expect(watchHtml).toContain(`<li><b>Two networks</b>${watched.map((c) => c.name).join(' and ')}.</li>`)
  })

  it('is offered on Ethereum and Gnosis only for exposed Safes', async () => {
    for (const chain of CHAINS) {
      const top = await buildSafe(chain, { owners: 'exposed' })
      const nodes = renderResult(top, [], chain) as unknown as FakeEl[]
      const next = findAll(nodes, (el) => el.attrs.class === 'next')
      const watchLinks = findAll(next, (el) => el.tag === 'a' && el.attrs.href === '../watch/')
      const text = textOf(next)
      if (chain.watched) {
        expect(watchLinks, chain.name).toHaveLength(1)
        expect(watchLinks[0].textContent).toBe('Watch this Safe')
        expect(text).toContain('let us watch it for changes')
      } else {
        expect(watchLinks, chain.name).toHaveLength(0)
        expect(text).not.toMatch(/watch/i)
        expect(text).toContain('Come back here after you change the signers.')
      }
      checkWording(text)
    }
  })

  it('describes what the Watch page checks for protected Safes on watched networks only', async () => {
    for (const short of ['eth', 'gno', 'base', 'bnb']) {
      const chain = chainByShortName(short)!
      const top = await buildSafe(chain, { owners: 'hash-based' })
      const nodes = renderResult(top, [], chain) as unknown as FakeEl[]
      const next = findAll(nodes, (el) => el.attrs.class === 'next')
      const watchLinks = findAll(next, (el) => el.tag === 'a' && el.attrs.href === '../watch/')
      const text = textOf(next)
      if (chain.watched) {
        expect(watchLinks, chain.name).toHaveLength(1)
        expect(watchLinks[0].textContent).toBe('Watch this Safe')
        expect(text).toContain('Watch it, to see when a signer shows new exposure, a guard changes, or the Safe gains or loses authority.')
        expect(text).not.toContain('when a signer or a module changes')
      } else {
        expect(watchLinks, chain.name).toHaveLength(0)
        expect(text).not.toMatch(/watch/i)
      }
      checkWording(text)
    }
  })
})

describe('Can’t tell from modules only', () => {
  it('explains that the module is why the check can’t tell, for one or more modules', async () => {
    const chain = chainByShortName('eth')!
    for (const [modules, title, lead] of [
      [1, 'Look at its module', 'Its module is why the answer is Can’t tell: a module can act without any signer, and this check doesn’t read what it can do.'],
      [2, 'Look at its 2 modules', 'Its modules are why the answer is Can’t tell: a module can act without any signer, and this check doesn’t read what they can do.'],
    ] as const) {
      const top = await buildSafe(chain, { owners: 'hash-based', modules })
      expect(top.report.verdict.kind).toBe('cannot-tell')
      expect(top.report.verdict.reasons).toEqual(['modules'])
      const nodes = renderResult(top, [], chain) as unknown as FakeEl[]
      const next = findAll(nodes, (el) => el.attrs.class === 'next')
      const text = textOf(next)
      expect(findAll(next, (el) => el.tag === 'h2')[0].textContent).toBe(title)
      expect(text).toContain(lead)
      expect(text).not.toContain('couldn’t read')
      checkWording(text)
    }
  })

  it('keeps the unreadable message when the module list is incomplete or another reason applies', async () => {
    const chain = chainByShortName('eth')!
    const top = await buildSafe(chain, { owners: 'hash-based', modules: 1 })
    top.report.modulesComplete = false
    const nodes = renderResult(top, [], chain) as unknown as FakeEl[]
    const next = findAll(nodes, (el) => el.attrs.class === 'next')
    expect(findAll(next, (el) => el.tag === 'h2')[0].textContent).toBe('Look at what we couldn’t read')

    const unofficial = await buildSafe(chain, { owners: 'hash-based', modules: 1 })
    unofficial.report.verdict.reasons = ['unofficial-safe']
    const nodes2 = renderResult(unofficial, [], chain) as unknown as FakeEl[]
    const next2 = findAll(nodes2, (el) => el.attrs.class === 'next')
    expect(findAll(next2, (el) => el.tag === 'h2')[0].textContent).toBe('Look at what we couldn’t read')
  })
})

describe('holds', () => {
  it('shows "not read" for token balances that could not be read and omits zero balances', async () => {
    const chain = chainByShortName('eth')!
    const top = await buildSafe(chain, { owners: 'exposed' })
    top.report.balances = {
      native: 1_500_000_000_000_000_000n,
      tokens: [
        { token: { address: addr('usdc'), symbol: 'USDC', decimals: 6 }, balance: null },
        { token: { address: addr('dai'), symbol: 'DAI', decimals: 18 }, balance: 0n },
        { token: { address: addr('weth'), symbol: 'WETH', decimals: 18 }, balance: 500_000_000_000_000_000n },
      ],
    }
    const nodes = renderResult(top, [], chain) as unknown as FakeEl[]
    const addrLine = findAll(nodes, (el) => el.attrs.class === 'addr')[0]
    expect(addrLine.textContent).toContain('Holds 1.5 ETH · USDC not read · 0.5 WETH')
    expect(addrLine.textContent).not.toContain('DAI')
    const pictureHolds = findAll(nodes, (el) => el.attrs.class === 'holds')[0]
    expect(pictureHolds.textContent).toBe('Holds 1.5 ETH · USDC not read · 0.5 WETH')
  })
})

describe('Other ways fold headings', () => {
  it('uses h3 headings under the h2 More details section', async () => {
    const chain = chainByShortName('eth')!
    const top = await buildSafe(chain, { owners: 'exposed' })
    const nodes = renderResult(top, [], chain) as unknown as FakeEl[]
    const ways = findAll(nodes, (el) => el.attrs.id === 'ways')
    expect(ways).toHaveLength(1)
    const headings = findAll(ways, (el) => /^h[1-6]$/.test(el.tag))
    expect(headings.map((el) => el.tag)).toEqual(['h3', 'h3', 'h3'])
  })
})
