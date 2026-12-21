// The password fields' mask (design/base.css, the mask font, Alpenglow Mask): its "#" at the body
// face's x-height and centred on the line, halfway between the body face's ascender and descender,
// where the caret's middle is (18 Dec, Q320: "make the hashes smaller inside the input field"), its
// advance scaled with it; the font's vertical metrics DM Mono's, as before, so a field's height and
// caret don't change. Read from the fonts the design copy loads, the WOFF2 files themselves.

import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { brotliDecompressSync } from 'node:zlib'
import { describe, expect, it } from 'vitest'

const ROOT = fileURLToPath(new URL('../..', import.meta.url))
const read = (path: string) => readFileSync(join(ROOT, path))

/** The WOFF2 format's known tables, by their index in a table's flags (WOFF2, 5.1). */
const KNOWN = 'cmap head hhea hmtx maxp name OS/2 post cvt_ fpgm glyf loca prep CFF_ VORG EBDT EBLC gasp hdmx kern LTSH PCLT VDMX vhea vmtx BASE GDEF GPOS GSUB EBSC JSTF MATH CBDT CBLC COLR CPAL SVG_ sbix acnt avar bdat bloc bsln cvar fdsc feat fmtx fvar gvar hsty just lcar mort morx opbd prop trak Zapf Silf Glat Gloc Feat Sill'
  .split(' ')
  .map((t) => t.replace('_', ' '))

/** A WOFF2 font's tables by tag, as they stand in its decompressed stream; glyf and loca may be
 * transformed, the tables read here never are. */
function tables(file: Buffer): Map<string, Buffer> {
  expect(file.toString('latin1', 0, 4)).toBe('wOF2')
  const count = file.readUInt16BE(12)
  const compressed = file.readUInt32BE(20)
  let at = 48
  const base128 = () => {
    let n = 0
    for (;;) {
      const b = file[at++]
      n = n * 128 + (b & 0x7f)
      if (!(b & 0x80)) return n
    }
  }
  const dir: { tag: string; length: number }[] = []
  for (let i = 0; i < count; i++) {
    const flags = file[at++]
    const tag = (flags & 0x3f) === 0x3f ? file.toString('latin1', at, (at += 4)) : KNOWN[flags & 0x3f]
    const version = flags >> 6
    const original = base128()
    // glyf and loca are transformed unless their version is 3; any other table if it isn't 0
    const transformed = tag === 'glyf' || tag === 'loca' ? version !== 3 : version !== 0
    dir.push({ tag, length: transformed ? base128() : original })
  }
  const data = brotliDecompressSync(file.subarray(at, at + compressed))
  const out = new Map<string, Buffer>()
  let offset = 0
  for (const t of dir) {
    out.set(t.tag, data.subarray(offset, (offset += t.length)))
  }
  return out
}

/** What the test reads of a font, in its own units per em. */
function metrics(path: string) {
  const t = tables(read(path))
  const head = t.get('head')!
  const hhea = t.get('hhea')!
  const os2 = t.get('OS/2')!
  return {
    em: head.readUInt16BE(18),
    // the font's bounding box, which is the one glyph's in a font of one drawn glyph
    box: { xMin: head.readInt16BE(36), yMin: head.readInt16BE(38), xMax: head.readInt16BE(40), yMax: head.readInt16BE(42) },
    ascender: hhea.readInt16BE(4),
    descender: hhea.readInt16BE(6),
    xHeight: os2.readInt16BE(86),
    capHeight: os2.readInt16BE(88),
    /** the advance of the glyph `i` in the font's order */
    advance: (i: number) => t.get('hmtx')!.readUInt16BE(Math.min(i, hhea.readUInt16BE(34) - 1) * 4),
  }
}

describe('the password mask', () => {
  // the fonts the design copy's CSS loads: the body face, DM Mono and the mask made from its "#"
  const mask = metrics('fonts/alpenglow-mask.woff2')
  const body = metrics('fonts/atkinson-next.woff2')
  const mono = metrics('fonts/dm-mono-400.woff2')
  const em = (n: number, font: { em: number }) => n / font.em

  it('loads first in every password field, the body face after it', () => {
    expect(read('design/base.css').toString()).toMatch(/input\[type="password"\] \{\s*font-family: var\(--font-password\);/)
    expect(read('design/tokens.css').toString()).toMatch(/--font-password: 'Alpenglow Mask', var\(--font-sans\);/)
  })

  it('its "#" as tall as the body face’s x-height, no longer a capital', () => {
    const tall = em(mask.box.yMax - mask.box.yMin, mask)
    expect(tall).toBeCloseTo(em(body.xHeight, body), 2)
    expect(tall).toBeLessThan(0.55)
  })

  it('centred on the line: halfway between the body face’s ascender and descender, where the caret’s middle is', () => {
    const middle = em((mask.box.yMin + mask.box.yMax) / 2, mask)
    expect(middle).toBeCloseTo(em((body.ascender + body.descender) / 2, body), 2)
    expect(mask.box.yMin).toBeGreaterThan(0)
  })

  it('its advance scaled with it, and the "#" in the middle of it, so the hashes stand as close as before', () => {
    // the "#" the glyph after .notdef; in DM Mono, as tall as a capital, in a 0.6 em advance
    const advance = mask.advance(1)
    expect(advance / (mask.box.yMax - mask.box.yMin)).toBeCloseTo(mono.advance(1) / mono.capHeight, 2)
    expect(em(advance, mask)).toBeLessThan(0.6)
    expect((mask.box.xMin + mask.box.xMax) / 2).toBeCloseTo(advance / 2, 0)
  })

  it('DM Mono’s vertical metrics, as before, so a field’s height and caret don’t change', () => {
    expect([mask.em, mask.ascender, mask.descender]).toEqual([mono.em, mono.ascender, mono.descender])
  })
})
