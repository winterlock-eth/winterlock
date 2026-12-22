// "→" in what the app says (#203): none of the three faces has U+2192, so a browser draws the
// character from another font, in another weight and place. A link on its own line keeps it in
// `<span aria-hidden="true"> →</span>`, which the design's CSS draws as the `nav-arrow` icon in the
// span's place (#189); running text says the way in words ("Settings, then Networks"). Comments
// may name it. The play page's own controls (src/play/) and the flat owner's developer screens,
// which only a development build on local chains opens (screens/flat-chains.tsx, the two chains;
// screens/flat-guardian.tsx, the guardian), are not the wallet's screens.
//
// A scan of the source, not a render: the character is wrong in any string on any screen, in any
// state, and a render checks only the states a test reaches. The sentences that name the way to a
// setting are rendered and read in test/rpc-pointers.test.ts.

import { existsSync, readFileSync, readdirSync, statSync } from 'node:fs'
import { join, relative } from 'node:path'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'

const SRC = fileURLToPath(new URL('../src', import.meta.url))
const NOT_THE_WALLET = ['play/', 'wasm/', 'screens/flat-chains.tsx', 'screens/flat-guardian.tsx']
const MORE_LINK = '<span aria-hidden="true"> →</span>'

const files = (dir: string): string[] =>
  readdirSync(dir).flatMap((name) => {
    const at = join(dir, name)
    return statSync(at).isDirectory() ? files(at) : /\.tsx?$/.test(name) ? [at] : []
  })

/** Each line of the app's code, outside comments, that has "→" where the CSS doesn't draw it. */
function arrows(): string[] {
  const found: string[] = []
  for (const file of files(SRC)) {
    const path = relative(SRC, file)
    if (NOT_THE_WALLET.some((p) => path.startsWith(p))) continue
    readFileSync(file, 'utf8')
      .split('\n')
      .forEach((line, i) => {
        if (/^\s*(\/\/|\/\*|\*)/.test(line)) return
        if (line.split(MORE_LINK).join('').includes('→')) found.push(`${path}:${i + 1}: ${line.trim()}`)
      })
  }
  return found
}

describe('"→" in what the app says (#203)', () => {
  it('appears only as a more-link’s drawn arrow: running text says the way in words', () => {
    expect(arrows()).toEqual([])
  })
})

describe('"≈" before an estimate in dollars (#203)', () => {
  it('is the body face’s own glyph, in a file of its own beside its Latin subset, which has none', () => {
    const tokens = readFileSync(join(SRC, '../../design/tokens.css'), 'utf8')
    const faces = (tokens.match(/@font-face \{[^}]*\}/g) ?? []).filter((f) => f.includes("font-family: 'Atkinson Next';"))
    // the last face that covers a character draws it
    expect(faces).toHaveLength(2)
    expect(faces[1]).toContain('unicode-range: U+2248;')
    const file = /url\('\.\.\/(fonts\/[^']+)'\)/.exec(faces[1])![1]
    expect(existsSync(join(SRC, '../..', file))).toBe(true)
  })
})
