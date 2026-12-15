// A site's host as the site bar shows it (lib/site-name.ts, #181): its subdomains and its registrable
// domain by the Public Suffix List that comes with the app (src/data/public-suffix-list.txt), and
// the script that makes that copy (scripts/update-psl.mjs).

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { cutSub, hostParts, letterOf, suffixesOf } from '../src/lib/site-name'
// @ts-expect-error: a script of the build, in plain JavaScript
import { build, rules } from '../scripts/update-psl.mjs'

const TEXT = readFileSync(new URL('../src/data/public-suffix-list.txt', import.meta.url), 'utf8')
const LIST = suffixesOf(TEXT)
const parts = (origin: string) => hostParts(origin, LIST)

describe('the registrable domain, never cut, and the subdomains before it', () => {
  it('as browsers find it: the longest rule of the list, a wildcard’s, an exception’s', () => {
    expect(parts('https://app.uniswap.org')).toEqual({ sub: 'app.', domain: 'uniswap.org' })
    expect(parts('https://uniswap.org')).toEqual({ sub: '', domain: 'uniswap.org' })
    expect(parts('https://a.b.shop.co.uk')).toEqual({ sub: 'a.b.', domain: 'shop.co.uk' })
    // a lookalike's start is subdomains: its registrable domain is its real ending
    expect(parts('https://uniswap.org.claim-rewards.example')).toEqual({ sub: 'uniswap.org.', domain: 'claim-rewards.example' })
    // hosts under a private suffix: each user's site is its own registrable domain
    expect(parts('https://uniswap-claim.github.io')).toEqual({ sub: '', domain: 'uniswap-claim.github.io' })
    expect(parts('https://www.app.uniswap-claim.vercel.app')).toEqual({ sub: 'www.app.', domain: 'uniswap-claim.vercel.app' })
    // a suffix of three labels or more
    expect(parts('https://x.bucket.s3.amazonaws.com').domain).toBe('bucket.s3.amazonaws.com')
    // "*.ck" and "!www.ck"
    expect(parts('https://a.shop.web.ck')).toEqual({ sub: 'a.', domain: 'shop.web.ck' })
    expect(parts('https://a.www.ck')).toEqual({ sub: 'a.', domain: 'www.ck' })
    // a TLD the list doesn't name: its last two labels (the list's default rule)
    expect(parts('https://deep.app.example')).toEqual({ sub: 'deep.', domain: 'app.example' })
  })

  it('the whole host where nothing may be cut: a public suffix itself, one label, an IP address, no list; the port with the domain', () => {
    expect(parts('https://github.io')).toEqual({ sub: '', domain: 'github.io' })
    expect(parts('http://localhost:5173')).toEqual({ sub: '', domain: 'localhost:5173' })
    expect(parts('http://127.0.0.1:8080')).toEqual({ sub: '', domain: '127.0.0.1:8080' })
    expect(parts('http://[::1]:3000')).toEqual({ sub: '', domain: '[::1]:3000' })
    expect(parts('https://app.example.org:8443')).toEqual({ sub: 'app.', domain: 'example.org:8443' })
    expect(hostParts('https://app.uniswap.org', null)).toEqual({ sub: '', domain: 'app.uniswap.org' })
    expect(parts('not an origin')).toEqual({ sub: '', domain: 'not an origin' })
  })

  it('an IDN stays in the punycode the browser gives, so a homograph never renders', () => {
    // "аpple.com" with a Cyrillic "а"
    expect(parts('https://xn--pple-43d.com')).toEqual({ sub: '', domain: 'xn--pple-43d.com' })
    expect(parts('https://app.xn--pple-43d.com').domain).toBe('xn--pple-43d.com')
    // the URL parser gives an origin typed in Unicode as punycode too
    expect(parts(new URL('https://аpple.com').origin).domain).toBe('xn--pple-43d.com')
  })

  it('the letter disc’s letter: the registrable domain’s first letter or digit', () => {
    expect(letterOf(parts('https://app.uniswap.org'))).toBe('U')
    expect(letterOf(parts('http://127.0.0.1:8080'))).toBe('1')
    expect(letterOf(parts('https://xn--pple-43d.com'))).toBe('X')
  })
})

describe('two lines at most: the subdomains’ first labels cut past them (cutSub)', () => {
  /** A host fits where its characters, each one wide, fill two lines of `room`, the registrable
   * domain `domain` after the subdomains shown; and the lengths asked. */
  const lines = (room: number, domain: string) => {
    const asked: number[] = []
    const fits = (shown: string) => {
      asked.push(shown.length)
      return shown.length + domain.length <= 2 * room
    }
    return { fits, asked }
  }

  it('none where the host fits, or where there are no subdomains', () => {
    expect(cutSub('app.', lines(20, 'uniswap.org').fits)).toBe(0)
    expect(cutSub('', lines(1, 'uniswap.org').fits)).toBe(0)
  })

  it('whole labels, as few as let the host fit, “…” in their place', () => {
    const sub = 'connect.wallet.app.example.org.'
    const domain = 'claim-rewards.example'
    // 31 + 21 characters in two lines of 22: "…" and 23 characters of the subdomains fit
    const cut = cutSub(sub, lines(22, domain).fits)
    expect(sub.slice(cut)).toBe('app.example.org.')
    // "…wallet.app.example.org." is a character too long; a cut inside "wallet." would have fitted,
    // but no label is cut in two
    expect(cut).toBe('connect.wallet.'.length)
    // in two lines of 24, the first label alone
    expect(sub.slice(cutSub(sub, lines(24, domain).fits))).toBe('wallet.app.example.org.')
  })

  it('all of them where even “…” and the registrable domain alone don’t fit: the registrable domain is never cut', () => {
    const { fits, asked } = lines(5, 'claim-rewards.example')
    expect(cutSub('app.example.org.', fits)).toBe('app.example.org.'.length)
    // a search over the labels' ends, not every character
    expect(asked.length).toBeLessThanOrEqual(4)
  })
})

describe('the copy of the list (scripts/update-psl.mjs)', () => {
  it('the bundled copy: its licence notice first, then the rules, each once, in byte order', () => {
    const lines = TEXT.trimEnd().split('\n')
    expect(lines[0]).toMatch(/^\/\/ This Source Code Form is subject to the terms of the Mozilla Public License, v\. 2\.0\./)
    const rest = lines.filter((l) => !l.startsWith('//'))
    expect(rest.length).toBeGreaterThan(5000)
    expect([...rest].sort()).toEqual(rest)
    expect(new Set(rest).size).toBe(rest.length)
    expect(LIST.rules.has('co.uk') && LIST.rules.has('github.io') && LIST.wild.has('ck') && LIST.except.has('www.ck')).toBe(true)
  })

  it('takes each line’s first word, an IDN in punycode, drops what isn’t a rule, and refuses a file that isn’t the list', () => {
    const many = Array.from({ length: 5000 }, (_, i) => `r${i}.example`).join('\n')
    const text = `// ===BEGIN ICANN DOMAINS===\ncom\n*.ck\n!www.ck\n中国 comment\n\n// ===BEGIN PRIVATE DOMAINS===\nbad_rule.com\n${many}\n`
    const r = rules(text)
    expect(r.rules.slice(0, 4)).toEqual(['!www.ck', '*.ck', 'com', 'r0.example'])
    expect(r.rules).toContain('xn--fiqs8s')
    expect(r.dropped).toBe(1)
    expect(() => rules('com\nnet\n')).toThrow(/ICANN and private sections/)
    expect(() => rules('// ===BEGIN ICANN DOMAINS===\n// ===BEGIN PRIVATE DOMAINS===\ncom\n')).toThrow(/fewer than 5000/)
    const out = build('a'.repeat(40), text)
    expect(out.data.split('\n')[0]).toMatch(/^\/\/ This Source Code Form/)
    expect(out.notice).toContain(`Commit: ${'a'.repeat(40)}`)
  })
})
