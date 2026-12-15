// The address pictures (design/visuals/addr-pic.js, ui.tsx's AddrPic and PicAddr): one picture per
// address, the same in any case, unrelated for a look-alike; and the cue, shown only for a signer
// known to sign with hash-based keys, never for a key or one the check can't tell: the badge on a
// 24 or 32 px picture alone, never a # beside or inside the address's text. Nothing here renders preact: the components are called as
// functions and their trees walked.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { type Address, type Hex, getAddress, keccak256 } from 'viem'
import { describe, expect, it } from 'vitest'
import { CUE, PICTURE_COLOURS, picture, pictureSvg, strata } from '../../design/visuals/addr-pic.js'
import { openDb } from '../src/lib/db'
import { type Signer, checkSafeSigners, signsHashBased } from '../src/lib/safe-check'
import { CHAIN, OWNER, PROPOSER, SAFE as TEAM, THIRD_OWNER, network, settings, standIns } from '../src/play/world'
import { AddrPic, HASH_WORDS, PicAddr } from '../src/ui'
import { randAddress } from './helpers'

const hashOf = (a: string) => keccak256(a.toLowerCase() as Hex, 'bytes')
const drawn = (a: string) => JSON.stringify(picture(hashOf(a)))

// a look-alike made as address poisoning makes them: the same characters at each end
const BOB = getAddress('0x5093c1a2b3c4d5e6f708192a3b4c5d6e7f802841')
const ALIKE = getAddress('0x5093f9e8d7c6b5a4938271605f4e3d2c1b0a2841')

/** A component's tree with every function component called, as preact would render it. */
type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (n && typeof n === 'object' && 'type' in n) {
    const v = n as Node
    if (typeof v.type === 'function') return expand((v.type as (p: unknown) => unknown)(v.props))
    return { ...v, props: { ...v.props, children: expand(v.props.children) } }
  }
  return n
}
const kids = (n: unknown): unknown[] => (n && typeof n === 'object' && 'props' in n ? [(n as Node).props.children].flat() : [])
const classOf = (n: unknown) => (n && typeof n === 'object' && 'props' in n ? String((n as Node).props.class ?? '') : '')
/** The elements in `n` (itself too) whose class list has `c`. */
function find(n: unknown, c: string): Node[] {
  if (Array.isArray(n)) return n.flatMap((x) => find(x, c))
  const here = classOf(n).split(' ').includes(c) ? [n as Node] : []
  return [...here, ...kids(n).flatMap((x) => find(x, c))]
}
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))

describe('the picture', () => {
  it('is the same every time for an address, and in its checksum’s capitals or in lower case', () => {
    const a = randAddress()
    expect(drawn(a)).toBe(drawn(a))
    expect(drawn(getAddress(a))).toBe(drawn(a.toLowerCase()))
    expect(drawn(getAddress(a))).toBe(drawn(`0x${a.slice(2).toUpperCase()}`))
    expect(pictureSvg(hashOf(a), 24)).toBe(pictureSvg(hashOf(getAddress(a)), 24))
  })

  it('differs for a look-alike with the same characters at each end, and for an address one character away', () => {
    expect(BOB.slice(0, 6)).toBe(ALIKE.slice(0, 6))
    expect(BOB.slice(-4)).toBe(ALIKE.slice(-4))
    expect(drawn(BOB)).not.toBe(drawn(ALIKE))
    const next = `${BOB.slice(0, 20)}${BOB[20].toLowerCase() === '0' ? '1' : '0'}${BOB.slice(21)}`
    expect(drawn(next)).not.toBe(drawn(BOB))
  })

  it('tells many addresses apart', () => {
    const seen = new Set(Array.from({ length: 2000 }, () => drawn(randAddress())))
    // pictures that match by chance are about one pair in ten million
    expect(seen.size).toBeGreaterThan(1990)
  })

  it('takes three of the five picture colours, the bands side by side at least 3:1 apart, its ridges in steps', () => {
    // the pairs at least 3:1 apart, as addr-pic.js lists them
    const apart = new Set(['0-2', '0-3', '0-4', '1-3', '1-4', '2-4'])
    const pair = (x: number, y: number) => `${Math.min(x, y)}-${Math.max(x, y)}`
    for (let i = 0; i < 500; i++) {
      const h = hashOf(randAddress())
      const { colours, upper, lower } = strata(h)
      expect(apart.has(pair(colours[0], colours[1]))).toBe(true)
      expect(apart.has(pair(colours[1], colours[2]))).toBe(true)
      expect(upper).toHaveLength(8)
      upper.forEach((y, x) => {
        expect(y).toBeGreaterThanOrEqual(1)
        expect(lower[x]).toBeGreaterThan(y)
        expect(lower[x]).toBeLessThanOrEqual(7)
        if (x) expect(Math.abs(y - upper[x - 1])).toBeLessThanOrEqual(1)
      })
      for (const s of picture(h)) expect(PICTURE_COLOURS).toContain(s.fill)
    }
    expect(PICTURE_COLOURS).toEqual(['--picture-1', '--picture-2', '--picture-3', '--picture-4', '--picture-5'])
  })

  it('is decoration: aria-hidden, at 16, 24 or 32 px', () => {
    for (const [size, cls] of [[16, 'addr-pic addr-pic--sm'], [24, 'addr-pic'], [32, 'addr-pic addr-pic--lg']] as const) {
      const p = expand(AddrPic({ address: BOB, size })) as Node
      expect(p.props.class).toBe(cls)
      expect(p.props['aria-hidden']).toBe('true')
      expect(p.props['data-testid']).toBe('addr-pic')
      expect(text(p)).toBe('')
    }
  })
})

describe('the cue', () => {
  const key = (address: Address): Signer => ({ address, kind: 'key', quantumSafe: false, signed: { state: 'not-known' }, delegated: false, published: false })

  it('only for a signer the check read as signing with hash-based keys', () => {
    const a = randAddress()
    expect(signsHashBased({ address: a, kind: 'winterlock', quantumSafe: true, toCreate: false })).toBe(true)
    // the member's own, before it is on this chain
    expect(signsHashBased({ address: a, kind: 'winterlock', quantumSafe: true, toCreate: true })).toBe(true)
    expect(signsHashBased({ address: a, kind: 'hash-based', quantumSafe: true })).toBe(true)
    // never a key, a passkey, a contract, one not read, nor one whose verifier the check doesn't know
    expect(signsHashBased(key(a))).toBe(false)
    expect(signsHashBased({ address: a, kind: 'passkey', quantumSafe: false })).toBe(false)
    expect(signsHashBased({ address: a, kind: 'contract', quantumSafe: null })).toBe(false)
    expect(signsHashBased({ address: a, kind: 'unknown', quantumSafe: null })).toBe(false)
    expect(signsHashBased({ address: a, kind: 'winterlock', quantumSafe: null, toCreate: false })).toBe(false)
    expect(signsHashBased({ address: a, kind: 'hash-based', quantumSafe: null })).toBe(false)
    // another Safe says whose signers protect it, not what signs: no cue
    expect(signsHashBased({ address: a, kind: 'safe', quantumSafe: true, class: 'hash-based' })).toBe(false)
  })

  it('on the play page’s team Safe: the Winterlock signer only, not the key that signed nor the one not known', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await settings(db, w)
    const r = await checkSafeSigners(CHAIN, TEAM, { db, you: OWNER })
    expect(r.signers.filter(signsHashBased).map((s) => s.address)).toEqual([OWNER])
    expect(r.signers.map((s) => s.address)).toEqual([OWNER, PROPOSER.address, THIRD_OWNER])
  })

  it('is the badge on a 24 or 32 px picture, never on 16 px, and only where asked', () => {
    const badges = (size: 16 | 24 | 32, hash?: boolean) => find(expand(AddrPic({ address: OWNER, size, hash })), 'addr-pic__cue')
    expect(badges(24, true)).toHaveLength(1)
    expect(badges(32, true)).toHaveLength(1)
    expect(badges(16, true)).toHaveLength(0)
    expect(badges(24)).toHaveLength(0)
    expect(badges(24, false)).toHaveLength(0)
    const [b] = badges(24, true)
    expect(b.props['data-testid']).toBe('addr-cue')
    const [svg] = kids(b) as Node[]
    expect(svg.props.viewBox).toBe(CUE.badge)
  })

  it('is one standard: in a line of text an address with the cue takes a 24 px picture with the badge, and nothing beside the address', () => {
    const tree = expand(PicAddr({ value: OWNER, hash: true }))
    const [pic] = find(tree, 'addr-pic')
    const [address] = find(tree, 'addr-short')
    expect(pic.props['data-size']).toBe(24)
    expect(pic.props.class).toBe('addr-pic')
    expect(find(pic, 'addr-pic__cue')).toHaveLength(1)
    // the address whole in its title, cut short in its text, with no # in or after it
    expect(text(address)).toBe(`${OWNER.slice(0, 8)}…${OWNER.slice(-6)}`)
    expect(address.props.title).toBe(OWNER)
    expect(find(tree, 'addr-cue')).toHaveLength(0)
    // the picture and the badge are a drawing: a screen reader hears the address and the words
    expect(text(pic)).toBe('')
    expect(text(tree)).toBe(`${OWNER.slice(0, 8)}…${OWNER.slice(-6)}, ${HASH_WORDS}`)
    // the second standard is gone from the design system: no # after an address (components.css, 40)
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    expect(css).not.toContain('\n.addr-cue {')
    expect(css).not.toContain('class="addr-cue"')
    // 8 px between it and the address: the badge reaches 6 px out of the picture
    const at = css.indexOf('\n.addr-pic-inline > .addr-pic:not(.addr-pic--sm) {')
    expect(at).toBeGreaterThan(-1)
    expect(css.slice(at, css.indexOf('}', at))).toContain('margin-inline-end: var(--space-2);')
  })

  it('stays away from an address it isn’t asked for, and its words say what signs, never whose it is', () => {
    const plain = expand(PicAddr({ value: BOB }))
    expect(find(plain, 'addr-pic__cue')).toHaveLength(0)
    expect(find(plain, 'addr-pic')[0].props['data-size']).toBe(16)
    expect(text(plain)).toBe(`${BOB.slice(0, 8)}…${BOB.slice(-6)}`)
    expect(HASH_WORDS).toBe('signs with hash-based keys')
  })

  it('covers a small corner of a 24 px picture: a quarter of its 12 px disc, 4.9 %, never the upper ridge nor the lower ridge’s first six columns', () => {
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    const value = (name: string) => tokens.match(new RegExp(`\\n\\s*${name}: ([^;]+);`))![1].trim()
    expect(value('--picture-cue-size')).toBe('var(--space-3)')
    expect(value('--picture')).toBe('var(--space-6)')
    const r = 12 / 2
    const share = (Math.PI * r * r) / 4 / (24 * 24)
    expect(share * 100).toBeCloseTo(4.9, 1)
    // a cell of the 8 by 8 grid is 3 px: the disc reaches 2 cells in from the corner
    const cells = r / (24 / 8)
    expect(cells).toBe(2)
    for (let i = 0; i < 300; i++) {
      const { upper } = strata(hashOf(randAddress()))
      // the upper ridge stands in rows 1 to 4, above the disc's rows 6 and 7
      expect(Math.max(...upper)).toBeLessThanOrEqual(8 - cells - 2)
    }
  })
})

describe('in Chrome’s 320 px side panel (#139, #147)', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }
  /** A length token in px, through the var() it names. */
  const px = (name: string): number => {
    const v = tokens.match(new RegExp(`\\n\\s*${name}: ([^;]+);`))![1].trim()
    const ref = v.match(/^var\((--[a-z0-9-]+)\)$/)
    if (ref) return px(ref[1])
    return v.endsWith('rem') ? parseFloat(v) * 16 : parseFloat(v)
  }
  // DM Mono's every character is 600 of its 1000 units; an address in blocks is "0x" and 4
  // characters, then four blocks of 4, a line, the blocks --space-2 apart (components.css, 31)
  const blocks = (size: number) => (6 + 4 * 4) * 0.6 * size + 4 * px('--space-2')
  // the band edge to edge gives back the screen's side space at each side and takes it as its
  // padding (--screen-side, 16 px since 14 Dec; stratum--bleed and stratum--panel, components.css, 1)
  const row = (panel: number) => panel - 2 * px('--screen-side')

  it('a named account’s short address stays whole on its line, at the label size', () => {
    expect(rule('.addr-pic-named__addr')).toContain('white-space: nowrap;')
    expect(rule('.addr-pic-named__addr')).toContain('font-size: var(--text-label);')
  })

  it('a picture and its short address in a line of text never part across lines', () => {
    for (const hash of [false, true]) {
      const tree = expand(PicAddr({ value: OWNER, hash })) as Node
      expect(classOf(tree)).toBe('addr-pic-inline')
      expect([find(tree, 'addr-pic'), find(tree, 'addr-short')].map((x) => x.length)).toEqual([1, 1])
    }
    expect(rule('.addr-pic-inline')).toContain('white-space: nowrap;')
  })

  it('the Safes a site may connect to take 24 px pictures, centred on the name’s line, and the row keeps its 44 px', () => {
    // the picture's margins take back what it stands over and under the name's 22.4 px line
    expect(rule('.addr-pic-named > .addr-pic')).toContain('margin-block: calc((var(--text-body) * var(--leading-label) - var(--picture)) / 2);')
    const line = px('--text-body') * 1.4
    const over = (line - px('--picture')) / 2
    expect(over).toBeCloseTo(-0.8, 5)
    expect(px('--picture') + 2 * over).toBeCloseTo(line, 5)
    expect(rule('.choice--account')).toContain('padding-block: calc((var(--target) - var(--text-body) * var(--leading-label)) / 2);')
    // the words beside a radio (20 px and a 12 px gap) and the picture with its 8 px: 224 px at 320,
    // 264 at 360; "Winterlock Wallet" (129.7 px, Atkinson Hyperlegible Next semibold at 16 px) and its
    // short address (126 px) share a line at 360, not at 320
    const words = (panel: number) => panel - 2 * px('--screen-side') - px('--space-5') - px('--space-3') - px('--picture') - px('--space-2')
    expect(words(320)).toBe(224)
    expect(words(360)).toBe(264)
    const both = 129.7 + px('--space-2') + 15 * 0.6 * px('--text-label')
    expect(both).toBeLessThanOrEqual(words(360))
    expect(both).toBeGreaterThan(words(320))
  })

  it('Activity’s other party: its 24 px picture in the row’s first column, centred, 8 px before its words; its short address whole beside the time', () => {
    // the row's grid (39): the first column the picture's, 8 px before the words
    expect(rule('.activity-row__main')).toContain('grid-template-columns: var(--picture) minmax(0, 1fr);')
    expect(rule('.activity-row__main')).toContain('column-gap: var(--space-2);')
    expect(rule('.activity-row__kind,\n.activity-row__pic')).toContain('place-items: center;')
    // at 320 px a line's words have 196 px: the words less the picture and its gap
    const line = 228 - px('--picture') - px('--space-2')
    expect(line).toBe(196)
    // the short address at the small size and the gap before the time leave the time at least 67 px
    const address = 15 * 0.6 * px('--text-small')
    expect(line - address - px('--space-3')).toBe(67)
  })

  it('a signing screen’s recipient in blocks takes the body’s size beside its 32 px picture where the lead size doesn’t fit', () => {
    const beside = px('--picture-lg') + px('--space-3')
    const lead = blocks(px('--text-lead')) + beside
    const body = blocks(px('--text-body')) + beside
    // the row: the panel less the screen's side space at each side, 288 px at 320, 328 at 360
    expect(rule('.stratum--panel')).toContain('padding: var(--space-4) var(--screen-side);')
    expect(rule('.stratum--bleed')).toContain('margin-inline: calc(-1 * var(--screen-side));')
    expect([row(320), row(360)]).toEqual([288, 328])
    const below = css.match(/@container \(width < ([\d.]+)rem\) \{\s*\.tx-summary--lead \.addr-pic-row \.addr-blocks[^{]*\{\s*font-size: var\(--text-body\);/)
    expect(below).not.toBeNull()
    const at = parseFloat(below![1]) * 16
    // at the lead size wherever it fits, the 360 px window among them
    expect(lead).toBeLessThanOrEqual(at)
    expect(row(360)).toBeGreaterThanOrEqual(at)
    // at the body's size in 320 px, where the lead size runs past the row
    expect(row(320)).toBeLessThan(at)
    expect(lead).toBeGreaterThan(row(320))
    expect(body).toBeLessThanOrEqual(row(320))
    // the picture stays 32 px: no rule makes it smaller there
    expect(css).not.toMatch(/\.addr-pic--lg \{\s*--addr-pic: var\(--picture\);/)
  })

  it('the Safe check’s signer line runs under the picture and the name, across the row', () => {
    expect(rule('.safe-check__signer > .addr-pic')).toContain('grid-row: 1;')
    expect(rule('.safe-check__signer:has(> .addr-pic) > .state-mark')).toContain('grid-column: 2 / -1;')
  })

  it('the Safe check’s name stands 8 px after its picture, its line’s glyph centred under the picture and its word under the name', () => {
    // in a row: the band, 12 px, the picture, 8 px, the name; the line 12 px after the band too
    expect(rule('.safe-check__signer:has(> .addr-pic)')).toContain('column-gap: 0;')
    expect(rule('.safe-check__signer > .addr-pic')).toContain('margin-inline: var(--space-3) var(--space-2);')
    expect(rule('.safe-check__signer:has(> .addr-pic) > .state-mark')).toContain('margin-inline-start: var(--space-3);')
    expect(rule('.safe-check__signer:has(> .addr-pic) > .state-mark .state-mark__glyph')).toContain('margin-inline: calc((var(--picture) - var(--space-4)) / 2);')
    expect(rule('.state-mark__glyph')).toContain('width: var(--space-4);')
    expect(rule('.state-mark')).toContain('gap: var(--space-2);')
    const pic = px('--picture')
    const glyph = px('--space-4')
    const side = (pic - glyph) / 2
    // from the picture's left edge: the name and the word start at the same place, 32 px
    const name = pic + px('--space-2')
    const word = side + glyph + side + px('--space-2')
    expect(name).toBe(32)
    expect(word).toBe(name)
    // the badge, a disc centred on the picture's bottom-right corner, stays clear of the glyph's box,
    // which starts a row gap under the picture, centred in the line's height
    const badge = px('--picture-cue-size') / 2
    const top = pic + px('--space-1') + (px('--text-label') * px('--leading-label') - glyph) / 2
    expect(rule('.safe-check__signer')).toContain('row-gap: var(--space-1);')
    expect(Math.hypot(pic - (side + glyph), top - pic)).toBeGreaterThan(badge)
    // the words' room at 320 px: "Signer of another make · can’t tell", 220.4 px of Atkinson
    // Hyperlegible Next semibold at 14 px, stays on one line, the band's lean reckoned for its height
    const words = row(320) - lean() - px('--space-4') - px('--space-3') - pic - px('--space-2')
    expect(words).toBeGreaterThan(220.4)
  })

  // Atkinson Hyperlegible Next's ascent, descent and caps, in em
  const ATKINSON = { ascent: 0.984, descent: 0.316, cap: 0.668 }
  /** A signer's band: from the picture's top to the baseline of the signer's line. */
  const band = () => {
    const size = px('--text-label')
    const line = size * px('--leading-label')
    return px('--picture') + px('--space-1') + line - (line - ATKINSON.cap * size) / 2
  }
  /** How far a band leans out at its foot: half its height times the slant. */
  const lean = () => (band() * Math.tan((Math.abs(px('--slant')) * Math.PI) / 180)) / 2

  it('the Safe check’s band runs from the picture’s top to the baseline of the signer’s line, so the row’s two lines stand centred against it', () => {
    const r = rule('.safe-check__signer')
    expect(r).toContain('--signer-band: calc(var(--picture) + var(--space-1) + (var(--text-label) * var(--leading-label) + 1cap) / 2);')
    expect(r).toContain('padding-inline-start: calc(var(--signer-band) * tan(var(--slant)) / -2);')
    // the row's font is the line's, so 1cap is its caps
    expect(r).toContain('font-size: var(--text-label);')
    expect(rule('.safe-check__signer::before')).toContain('margin-bottom: calc((var(--text-label) * var(--leading-label) - 1cap) / 2);')
    const size = px('--text-label')
    const line = size * px('--leading-label')
    // the line's caps stand in its middle: under the baseline as much as over the caps
    const baseline = (line - (ATKINSON.ascent + ATKINSON.descent) * size) / 2 + ATKINSON.ascent * size
    expect(line - baseline).toBeCloseTo((line - ATKINSON.cap * size) / 2, 6)
    // ink to ink: the band's top is the picture's, its foot the line's baseline; 47.6 px before,
    // when it ran to the line's foot, 5.1 px under the baseline
    expect(band()).toBeCloseTo(px('--picture') + px('--space-1') + baseline, 6)
    expect(band()).toBeCloseTo(42.5, 1)
    expect(px('--picture') + px('--space-1') + line - band()).toBeCloseTo(5.1, 1)
    // its lean, 7.0 px in at the row's start, and its top 5.0 px clear of the picture (4.1 before)
    expect(lean()).toBeCloseTo(7.0, 1)
    expect(px('--space-3') - lean()).toBeCloseTo(5.0, 1)
  })

  it('the Safe check’s “signers must sign” stands on the numerals’ baseline, as their “of”', () => {
    expect(rule('.safe-check__threshold')).toContain('align-items: baseline;')
    expect(rule('.safe-check__threshold')).not.toContain('align-items: center;')
    // the "of" is inline in the numerals, so on their baseline already
    expect(css).toContain('<span class="safe-check__numerals">2 <span class="safe-check__of">of</span> 3</span> <span class="safe-check__needs">signers must sign</span>')
    // where it stood centred: Bricolage Grotesque's ascent and descent (0.93, 0.27 em) at 72 px in a
    // 1.04 line, Atkinson Hyperlegible Next's (0.984, 0.316) at 14 px in a 1.4 line
    const numerals = px('--text-poster') * 1.04
    const digits = (numerals - 1.2 * px('--text-poster')) / 2 + 0.93 * px('--text-poster')
    const words = px('--text-label') * 1.4
    const centred = (numerals - words) / 2 + (words - 1.3 * px('--text-label')) / 2 + 0.984 * px('--text-label')
    expect(digits - centred).toBeCloseTo(19.1, 1)
    // on the baseline the words' line stays inside the numerals'
    expect(digits - 0.984 * px('--text-label') - (words - 1.3 * px('--text-label')) / 2 + words).toBeLessThan(numerals)
  })

  it('on joining, the Safe’s own row stands over its check with no rule under it, the check 24 px under its last line', () => {
    expect(rule('.safe-check__safe > .list-row')).toContain('border-bottom: 0;')
    expect(rule('.list')).toContain('border-top: var(--rule-w) solid var(--rule);')
    // the row's 4 px under its words and the screen's gap (the extension's body, 20 px): 24 px, on
    // the 8 px grid (a list row's 12 px made it 32)
    const styles = readFileSync(new URL('../src/styles.css', import.meta.url), 'utf8')
    expect(styles.slice(styles.indexOf('\n.body {'), styles.indexOf('}', styles.indexOf('\n.body {')))).toContain('gap: var(--space-5);')
    expect(rule('.safe-check__safe > .list-row')).toContain('padding-bottom: var(--space-1);')
    const below = px('--space-1') + px('--space-5')
    expect(below).toBe(24)
    expect(below % 8).toBe(0)
  })

  it('the Safe check’s parts stand 12 px apart, the verdict 24 px after the rows', () => {
    expect(rule('.safe-check')).toContain('gap: var(--space-3);')
    expect(rule('.safe-check__signers + .safe-check__verdict')).toContain('margin-top: var(--space-3);')
    expect(px('--space-3') + px('--space-3')).toBe(24)
    // the rows 12 px apart and a row's two lines 4, as before
    expect(rule('.safe-check__signers')).toContain('gap: var(--space-3);')
    expect(rule('.safe-check__way')).toContain('gap: var(--space-2);')
  })
})
