// The page's own sentences (src/page/words.ts) and its list of public Safes (index.html).

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { FINDING_ORDER } from '../src/lib'
import { parseSafeInput, routeFor } from '../src/lib/input'
import { changesFor, verdictOf } from '../src/lib/model'
import type { OwnerClass, OwnerFacts, OwnerReport, SafeReport } from '../src/lib/types'
import { findingMeaning, nestedLine, pathsFor } from '../src/page/words'

const A = '0x1111111111111111111111111111111111111111' as const

function safe(threshold: number, classes: OwnerClass[], modules = 0, over: Partial<SafeReport> = {}, facts?: OwnerFacts[]): SafeReport {
  const owners: OwnerReport[] = classes.map((c, i) => ({ address: A, class: c, facts: facts?.[i] ?? { kind: 'key', nonce: 1 } }))
  return {
    threshold,
    owners,
    modules: Array(modules).fill(A),
    modulesComplete: true,
    official: { proxy: true, singleton: true },
    verdict: verdictOf({ threshold, classes, modules, official: true }),
    ...over,
  } as SafeReport
}

const everyText = (r: SafeReport) => {
  const p = pathsFor(r)!
  return [...p.paths.flatMap((x) => [x.title, x.outcome, x.text, ...x.more]), p.modules]
}

describe('the three paths', () => {
  it('come in order: add, add and raise, replace', () => {
    expect(pathsFor(safe(3, Array(5).fill('exposed')))!.paths.map((p) => p.id)).toEqual(['add', 'add-and-raise', 'replace'])
  })

  it('adding a key alone never counts as protection', () => {
    for (const t of [1, 2, 3]) {
      const add = pathsFor(safe(t, ['exposed', 'not-known', 'exposed']))!.paths[0]
      expect(add.state).toBe('pending')
      expect(add.outcome).toBe('Protects nothing on its own')
      expect(add.text).toContain('The old keys can still sign without it.')
    }
  })

  it('the raised threshold is out of the old keys’ reach, and the replaced ones are enough: the library agrees', () => {
    const kinds: OwnerClass[] = ['exposed', 'not-known', 'unknown', 'hash-based']
    for (const a of kinds) for (const b of kinds) for (const c of kinds) for (const t of [1, 2, 3]) {
      const classes = [a, b, c]
      const r = safe(t, classes)
      const old = classes.filter((x) => x !== 'hash-based').length
      const p = pathsFor(r)
      if (old < t) {
        expect(p).toBeNull()
        continue
      }
      const { threshold, owners } = p!.raised
      expect(owners).toBe(4)
      const verdict = (at: number, cs: OwnerClass[]) => verdictOf({ threshold: at, classes: cs, modules: 0, official: true }).kind
      expect(verdict(threshold, [...classes, 'hash-based'])).toBe('protected')
      expect(verdict(threshold - 1, [...classes, 'hash-based'])).not.toBe('protected')
      expect(verdict(t, [...classes, 'hash-based'])).not.toBe('protected')
      const change = changesFor(r.verdict).find((x) => x.type === 'replace-owners')!
      expect(p!.paths[2].outcome).toMatch(new RegExp(`^Helps once ${change.type === 'replace-owners' && change.count} `))
    }
  })

  it('says a module can bypass every path, and names those enabled', () => {
    for (const n of [0, 1, 2]) expect(pathsFor(safe(1, ['exposed'], n))!.modules).toContain('A module can act without the owners, whichever path you take.')
    expect(pathsFor(safe(1, ['exposed'], 2))!.modules).toContain('2 modules enabled')
    expect(pathsFor(safe(1, ['exposed'], 0, { modulesComplete: false }))!.modules).toContain('couldn’t read')
    const inner = safe(1, ['exposed'], 1)
    expect(pathsFor(safe(1, ['exposed'], 0, {}, [{ kind: 'safe', report: inner } as OwnerFacts]))!.modules).toContain('a Safe among its owners does')
    expect(pathsFor(safe(1, ['exposed']))!.modules).not.toContain('among its owners')
  })

  it('warns when every owner would have to sign', () => {
    expect(everyText(safe(1, ['exposed', 'exposed'])).join(' ')).toContain('one lost key locks the Safe')
    expect(everyText(safe(1, ['exposed', 'hash-based'])).join(' ')).not.toContain('one lost key locks the Safe')
  })

  it('gives no path for a Safe whose code isn’t verified', () => {
    expect(pathsFor(safe(1, ['exposed'], 0, { official: { proxy: true, singleton: false } }))).toBeNull()
  })

  it('keeps to the page’s wording rules', () => {
    const texts = [...everyText(safe(2, ['exposed', 'unknown', 'exposed'], 1)), ...FINDING_ORDER.map((id) => findingMeaning({ id, items: [] }))]
    for (const s of texts) {
      expect(s.replace(/Safe’s|Safes?\b/g, '')).not.toMatch(/\bsafe\b|\bsecure\b|quantum-proof|quantum-safe/i)
      expect(s).not.toMatch(/\bscore\b|\d+\s*%|\byears?\b|\bnow\b|\burgent|never signed/i)
    }
  })
})

describe('an exposed Safe among the owners', () => {
  const inner = safe(3, ['exposed', 'exposed', 'exposed', 'not-known', 'not-known'])
  const nested: OwnerFacts = { kind: 'safe', report: inner }

  it('is never said to have a public key of its own', () => {
    expect(nestedLine(safe(1, ['exposed'], 0, {}, [nested]))).toBe('This Safe’s only owner is another Safe, which needs 3 of its 5 owners. Enough of those owners are exposed to sign for both Safes.')
    expect(nestedLine(safe(2, ['exposed', 'exposed'], 0, {}, [nested, { kind: 'key', nonce: 1 }]))).toBe(
      'This Safe needs 2 of its 2 owners. All 2 are exposed, 1 by its own public key and 1 as a Safe whose owners are exposed: enough to reach the threshold.',
    )
  })

  it('leaves the library’s sentence for plain keys', () => {
    expect(nestedLine(safe(1, ['exposed']))).toBeNull()
  })
})

describe('the public Safes on the page', () => {
  const html = readFileSync(new URL('../index.html', import.meta.url), 'utf8')
  const list = html.split('examples--public">')[1].split('</ul>')[0]
  const cards = list.split('<li>').slice(1)

  it('are six, the nested one first, and none is folded away', () => {
    expect(cards.map((c) => /ex__title">([^<]+)</.exec(c)![1])).toEqual(['CoW DAO USDC', 'ENS Ecosystem', 'Balancer Treasury', 'Aave Guardian', 'CoW DAO', 'Guarded Safe'])
    expect(html.indexOf('examples--public')).toBeLessThan(html.indexOf('<details'))
    expect(html).not.toMatch(/id="examples"[^>]*hidden/)
  })

  it('each opens its own check, shows the same address, and links its source', () => {
    for (const c of cards) {
      const route = /class="ex" href="([^"]+)"/.exec(c)![1]
      const p = parseSafeInput(route)
      if (!p.ok) throw new Error(p.error)
      expect(routeFor(p.chain, p.address)).toBe(route)
      expect(p.chain.testnet).toBe(false)
      expect(c).toContain(`data-blockie="${p.address}"`)
      expect(c).toContain(`${p.address.slice(0, 6)}…${p.address.slice(-4)}`)
      expect(c).toMatch(new RegExp(`${p.chain.name} · needs \\d of \\d`))
      expect(c).toMatch(/class="ex__src" href="https:\/\/[^"]+" rel="noopener noreferrer"/)
    }
  })

  it('the list says when its details were read', () => {
    expect(html).toMatch(/Details as read on 22 December 2026, at Ethereum block [\d,]+ and Gnosis block [\d,]+\./)
  })
})
