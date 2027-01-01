// The page's own sentences (src/page/words.ts) and its list of public Safes (index.html).

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { FINDING_ORDER } from '../src/lib'
import { parseSafeInput, routeFor } from '../src/lib/input'
import { changesFor, verdictOf } from '../src/lib/model'
import type { AccountReport, OwnerClass, OwnerFacts, OwnerReport, SafeReport } from '../src/lib/types'
import { accountHeadline, findingMeaning, moduleLine, nestedLine, nextFor, pathsFor, safeHeadline, safeLine } from '../src/page/words'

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

describe('the answer and what to do', () => {
  const five = safe(3, ['exposed', 'exposed', 'exposed', 'not-known', 'not-known'])

  it('an exposed Safe: what it means, the numbers, and that nobody is known to be able to', () => {
    expect(safeHeadline(five)).toBe('A quantum computer could sign for this Safe')
    expect(safeLine(five)).toBe('It needs 3 of its 5 signers, and 3 have already shown their public key. A strong enough computer could work out the private keys from that. None that we know of can.')
    expect(safeLine(safe(1, ['exposed', 'not-known']))).toContain('1 has already shown its public key. A strong enough computer could work out the private key from that.')
    expect(safeLine(safe(1, ['exposed']))).toContain('Its only signer has already shown its public key.')
  })

  it('an exposed Safe with published private keys says anyone can sign for them', () => {
    const pub = (list = 'the keys that are the numbers 1 to 10'): OwnerFacts => ({ kind: 'key', nonce: 0, published: list })
    const key: OwnerFacts = { kind: 'key', nonce: 1 }

    // Enough published keys to reach the threshold (matches sep:0x89A6…5687: 3 of 4, 3 published)
    const threeOfFour = safe(3, ['exposed', 'exposed', 'exposed', 'not-known'], 0, {}, [pub(), pub(), pub(), { kind: 'key', nonce: 0 }])
    expect(safeHeadline(threeOfFour)).toBe('Some of this Safe’s private keys are public')
    expect(safeLine(threeOfFour)).toBe('It needs 3 of its 4 signers, and 3 have published private keys: anyone can sign for them and reach the threshold.')
    expect(safeLine(threeOfFour)).not.toContain('None that we know of can.')

    const oneOfOne = safe(1, ['exposed'], 0, {}, [pub()])
    expect(safeLine(oneOfOne)).toBe('Its only signer’s private key is public: anyone can sign for it.')

    const oneOfTwo = safe(1, ['exposed', 'not-known'], 0, {}, [pub(), { kind: 'key', nonce: 0 }])
    expect(safeLine(oneOfTwo)).toBe('It needs 1 of its 2 signers, and 1 has a published private key: anyone can sign for it and reach the threshold.')

    // Fewer published keys than the threshold
    const mixedOne = safe(2, ['exposed', 'exposed', 'not-known'], 0, {}, [pub(), key, { kind: 'key', nonce: 0 }])
    expect(safeLine(mixedOne)).toBe('It needs 2 of its 3 signers. 1 has a published private key, so anyone can sign for it; 1 more has shown its public key. A strong enough computer could work out the private key from that. None that we know of can.')

    const mixedTwo = safe(3, ['exposed', 'exposed', 'exposed', 'not-known'], 0, {}, [pub(), pub(), key, { kind: 'key', nonce: 0 }])
    expect(safeLine(mixedTwo)).toBe('It needs 3 of its 4 signers. 2 have published private keys, so anyone can sign for them; 1 more has shown its public key. A strong enough computer could work out the private key from that. None that we know of can.')

    const mixedRestPlural = safe(3, ['exposed', 'exposed', 'exposed', 'not-known'], 0, {}, [pub(), key, key, { kind: 'key', nonce: 0 }])
    expect(safeLine(mixedRestPlural)).toBe('It needs 3 of its 4 signers. 1 has a published private key, so anyone can sign for it; 2 more have shown their public key. A strong enough computer could work out the private keys from that. None that we know of can.')

    for (const r of [threeOfFour, oneOfOne, oneOfTwo, mixedOne, mixedTwo, mixedRestPlural]) {
      const s = safeLine(r)!
      expect(s.replace(/Safe’s|Safes?\b/g, '')).not.toMatch(/\bsafe\b|\bsecure\b|quantum-proof|quantum-safe/i)
      expect(s).not.toMatch(/\bscore\b|\d+\s*%|\byears?\b|\bnow\b|\burgent|never signed/i)
    }
  })

  it('leaves the numbers to the other sentences where a Safe is among the signers', () => {
    expect(safeLine(safe(1, ['exposed'], 0, {}, [{ kind: 'safe', report: five } as OwnerFacts]))).toBeNull()
  })

  it('the next step replaces as many as the library says are needed', () => {
    for (const [r, title] of [
      [five, 'Replace 3 of its 5 signers'],
      [safe(1, ['exposed']), 'Replace its signer'],
      [safe(1, ['exposed', 'exposed']), 'Replace all 2 signers'],
      [safe(2, ['exposed', 'exposed', 'hash-based']), 'Replace 1 of its 3 signers'],
    ] as const) {
      const p = pathsFor(r)!
      const change = changesFor(r.verdict).find((x) => x.type === 'replace-owners')!
      expect(p.replace).toBe(change.type === 'replace-owners' && change.count)
      expect(nextFor(r, p).title).toBe(title)
    }
  })

  it('names modules only where there are some, or where they couldn’t be read', () => {
    expect(moduleLine(five)).toBeNull()
    expect(moduleLine(safe(1, ['exposed'], 1))).toBe('Look at its module too: a module can act without any signer.')
    expect(moduleLine(safe(1, ['exposed'], 2))).toContain('its 2 modules')
    expect(moduleLine(safe(1, ['exposed'], 0, { modulesComplete: false }))).toContain('couldn’t read')
  })

  it('a wallet: exposed, published, or nothing found here', () => {
    const wallet = (cls: OwnerClass, facts: Partial<OwnerFacts>) => accountHeadline({ class: cls, facts: { kind: 'key', nonce: 1, ...facts } } as AccountReport)
    expect(wallet('exposed', {})).toBe('A quantum computer could sign for this wallet')
    expect(wallet('exposed', { published: 'a list' } as Partial<OwnerFacts>)).toBe('Anyone can sign for this wallet')
    expect(wallet('not-known', { nonce: 0 } as Partial<OwnerFacts>)).toBe('We found no public key for this address here')
  })

  it('keeps to the page’s wording rules', () => {
    for (const s of [safeHeadline(five)!, safeLine(five)!, nextFor(five, pathsFor(five)!).text]) expect(s.replace(/Safe’s|Safes?\b/g, '')).not.toMatch(/\bsafe\b|\bsecure\b|quantum-proof|quantum-safe|\bnow\b|\burgent/i)
  })
})

describe('the check button', () => {
  it('has no loading animation of its own: the result shows the only one', () => {
    const main = readFileSync(new URL('../src/page/main.ts', import.meta.url), 'utf8')
    expect(main.match(/bandsEl\('loading'\)/g)).toHaveLength(1)
    expect(main).not.toMatch(/go\.setAttribute\('aria-busy'/)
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
      // the source is in the fold under the cards
      const name = /ex__title">([^<]+)</.exec(c)![1]
      expect(html).toMatch(new RegExp(`<li><strong>${name}\\.</strong> [^<]+<a href="https://[^"]+" rel="noopener noreferrer">Source`))
    }
  })

  it('the list says when its details were read', () => {
    expect(html).toMatch(/Details as read on 22 December 2026, at Ethereum block [\d,]+ and Gnosis block [\d,]+\./)
  })
})
