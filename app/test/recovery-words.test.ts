// Setup's recovery words in the catalog (screens/recovery-words.tsx; #274 and #279): 24 words by
// default, numbered down each column, under a lead with the warning, one quiet button under the
// words to switch to 12, the line over the words on 12, and the check a word at a time; the play
// states that show them. Nothing here renders preact: the hooks are a first render's, so the screens
// are called as functions and their trees walked, the Screen and its foot kept as nodes.

import { readFileSync } from 'node:fs'
import { describe, expect, it, vi } from 'vitest'
import { STATES } from '../src/play/states'
import { SAMPLE_WORDS, WORD_TEXTS, WordCheckScreen, WordsScreen, type WordCount, wordsRoute } from '../src/screens/recovery-words'
import { Screen, ScreenFoot } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
}))

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function' && n.type !== Screen && n.type !== ScreenFoot) return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
const testid = (id: string) => (n: Node) => n.props['data-testid'] === id

const words = (start: WordCount) => expand(WordsScreen({ start })) as Node
/** The body's parts in order, by what they are. */
const parts = (screen: Node) =>
  kids(screen).map((n) => {
    const node = n as Node
    const id = node.props['data-testid']
    if (id) return String(id)
    if (node.type === ScreenFoot) return 'foot'
    if (classed('actions')(node)) return 'actions'
    if (classed('sr-only')(node)) return 'said'
    return String(node.type)
  })

/** The design copy (design/components.css) and a rule of it, `selector { … }`, at the top level or,
 * with `within`, inside the block that `within` opens. */
const CSS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
function rule(selector: string, within?: string): string {
  let from = 0
  let indent = ''
  if (within) {
    from = CSS.indexOf(`\n${within} {`)
    expect(from, within).toBeGreaterThan(-1)
    indent = '  '
  }
  const at = CSS.indexOf(`\n${indent}${selector} {`, from)
  expect(at, selector).toBeGreaterThan(-1)
  if (within) expect(CSS.slice(from, at)).not.toMatch(/\n}/)
  return CSS.slice(at, CSS.indexOf('}', at))
}

/** The BIP-39 English list, from the core (core/src/wordlist.rs). */
const BIP39 = new Set(readFileSync(new URL('../../core/src/wordlist.rs', import.meta.url), 'utf8').match(/"[a-z]+"/g)!.map((w) => w.slice(1, -1)))

describe('the recovery words', () => {
  it('reads the route: the count and the check, 24 where it names no count', () => {
    expect(wordsRoute(['words', '12'])).toEqual({ count: 12, check: false })
    expect(wordsRoute(['words', '24', 'confirm'])).toEqual({ count: 24, check: true })
    expect(wordsRoute(['words', '12', 'confirm'])).toEqual({ count: 12, check: true })
    expect(wordsRoute(['words'])).toEqual({ count: 24, check: false })
    expect(wordsRoute(['words', '18'])).toEqual({ count: 24, check: false })
  })

  it('has sample words from the BIP-39 list, 24 and 12 of them, the longest eight letters, none twice', () => {
    expect(BIP39.size).toBe(2048)
    for (const n of [24, 12] as const) {
      expect(SAMPLE_WORDS[n]).toHaveLength(n)
      expect(new Set(SAMPLE_WORDS[n]).size).toBe(n)
      for (const w of SAMPLE_WORDS[n]) expect(BIP39.has(w), w).toBe(true)
      expect(Math.max(...SAMPLE_WORDS[n].map((w) => w.length))).toBe(8)
    }
  })

  it('shows the words numbered from 01 and in order, in DM Mono’s classes, the title naming the count', () => {
    for (const n of [24, 12] as const) {
      const s = words(n)
      expect(s.type).toBe(Screen)
      expect(s.props.title).toBe(`Your ${n} words`)
      expect(s.props.data).toEqual({ count: String(n) })
      const list = find(s, classed('word-grid__list'))[0]
      expect(list.type).toBe('ol')
      expect(list.props['data-count']).toBe(n)
      // the list in order, so a screen reader reads 1, 2, 3 …
      const items = find(s, classed('word-grid__item'))
      expect(items).toHaveLength(n)
      expect(items.map((i) => text(find(i, classed('word-grid__num'))[0]))).toEqual(SAMPLE_WORDS[n].map((_, i) => String(i + 1).padStart(2, '0')))
      expect(items.map((i) => text(find(i, classed('word-grid__word'))[0]))).toEqual(SAMPLE_WORDS[n])
      // the setup's steps, at the words' step, named for the count
      expect(s.props.steps).toMatchObject({ at: 1, steps: ['Choose a lock', `Your ${n} words`, 'Check your words', 'Your Winterlock Wallet'] })
    }
  })

  it('numbers the words down each column on night: 1–8, 9–16 and 17–24; on 12, 1–4, 5–8 and 9–12', () => {
    const list = '.stratum--night .word-grid:not(.word-grid--input) .word-grid__list'
    expect(rule(list)).toContain('grid-template-columns: repeat(3, minmax(0, 1fr))')
    expect(rule(list)).toContain('grid-auto-flow: column')
    const rows = (n: WordCount) => {
      const r = (n === 12 ? rule(`${list}[data-count="12"]`) : rule(list)).match(/grid-template-rows: repeat\((\d+), auto\)/)
      return Number(r?.[1])
    }
    // placed a column at a time, item i (from 0) stands in column ⌊i / rows⌋
    const columns = (n: WordCount) => {
      const out: string[][] = [[], [], []]
      find(words(n), classed('word-grid__num')).forEach((num, i) => out[Math.floor(i / rows(n))].push(text(num)))
      return out.map((c) => `${c[0]}–${c[c.length - 1]}`)
    }
    expect(columns(24)).toEqual(['01–08', '09–16', '17–24'])
    expect(columns(12)).toEqual(['01–04', '05–08', '09–12'])
  })

  it('under the words one quiet button naming the other count, then the next step; on 12 the line over the words', () => {
    expect(parts(words(24))).toEqual(['p', 'said', 'words', 'word-swap', 'foot'])
    expect(parts(words(12))).toEqual(['p', 'said', 'word-hint', 'words', 'word-swap', 'foot'])
    expect(text(find(words(24), testid('word-swap'))[0])).toBe('Use 12 words instead')
    expect(text(find(words(12), testid('word-swap'))[0])).toBe('Use 24 words instead')
    expect(find(words(24), testid('word-swap'))[0].props.class).toBe('word-length__swap')
    // A's counts and C's toggle are gone
    for (const n of [24, 12] as const) expect(find(words(n), (x) => x.props['data-testid'] === 'word-length' || x.props['data-testid'] === 'words-foot')).toEqual([])
  })

  it('says in the lead what must be said: in order, and the warning, “Never tell anyone” stressed, not even us', () => {
    expect(WORD_TEXTS.lead).toBe('Write them down in order.')
    expect(WORD_TEXTS.warning).toEqual({ stressed: 'Never tell anyone', rest: ', not even us.' })
    for (const n of [24, 12] as const) {
      const lead = kids(words(n))[0] as Node
      expect(lead.type).toBe('p')
      expect(text(lead)).toBe('Write them down in order. Never tell anyone, not even us.')
      const stress = find(lead, classed('word-warning'))
      expect(stress.map((x) => x.type)).toEqual(['strong'])
      expect(stress.map(text)).toEqual(['Never tell anyone'])
      // the stressed words are the lead's own, not cut from a sentence
      expect(kids(lead).at(-1)).toBe(', not even us.')
      for (const gone of ['into a site', 'only way back', 'scamming']) expect(text(lead)).not.toContain(gone)
    }
  })

  it('says the line only on 12, over the words: shorter, not ready for stronger keys, no promise to switch later', () => {
    expect(WORD_TEXTS.hint).toBe('12 words: shorter, not ready for stronger keys.')
    expect(find(words(24), testid('word-hint'))).toEqual([])
    const hint = find(words(12), testid('word-hint'))
    expect(hint.map(text)).toEqual([WORD_TEXTS.hint])
    expect(hint[0].props.class).toBe('word-length__hint')
    // the live region is there from the first render, empty until a switch
    for (const n of [24, 12] as const) expect(find(words(n), (x) => x.props['aria-live'] === 'polite').map(text)).toEqual([''])
  })

  it('draws the words as text alone: in no attribute, title or route of the words or their check, and refuses to copy them', () => {
    for (const count of [24, 12] as WordCount[])
      for (const screen of [words(count), expand(WordCheckScreen({ count })) as Node])
        for (const n of find(screen, () => true)) {
          const { children: _, ...attrs } = n.props
          const said = JSON.stringify(attrs, (_k, v) => (typeof v === 'function' ? undefined : v))
          for (const w of SAMPLE_WORDS[count]) expect(said).not.toMatch(new RegExp(`\\b${w}\\b`))
        }
    const grid = find(words(24), testid('words'))[0].props as Record<string, (e: unknown) => void>
    for (const on of ['onCopy', 'onCut', 'onDragStart']) {
      let refused = false
      grid[on]({ preventDefault: () => (refused = true) })
      expect(refused, on).toBe(true)
    }
  })

  it('goes on to the check of the same count', () => {
    expect(find(words(12), testid('words-written'))[0].props.href).toBe('#/words/12/confirm')
    expect(find(words(24), testid('words-written'))[0].props.href).toBe('#/words/24/confirm')
    expect(find(words(24), testid('words-written'))[0].props.class).toBe('btn btn--primary')
  })

  it('checks three of the words on 24 and on 12, a word at a time, each among four of the person’s own', () => {
    for (const n of [24, 12] as const) {
      const s = expand(WordCheckScreen({ count: n })) as Node
      expect(s.props.title).toBe('Check your words')
      expect(s.props.back).toBe(`/words/${n}`)
      expect(s.props.steps).toMatchObject({ at: 2 })
      const check = find(s, classed('word-check'))[0]
      const at = Number(check.props['data-position'])
      expect(text(find(check, classed('word-check__ask'))[0])).toBe(`Word #${at} , 1 of 3`)
      const choices = find(check, classed('word-check__choice')).map(text)
      expect(choices).toHaveLength(4)
      expect(choices).toContain(SAMPLE_WORDS[n][at - 1])
      for (const c of choices) expect(SAMPLE_WORDS[n]).toContain(c)
      expect(WORD_TEXTS.checked(n)).toBe(`All three match your ${n} words.`)
    }
    // the same questions on each visit, so a state shows the same screen
    const first = (n: WordCount) => find(expand(WordCheckScreen({ count: n })), classed('word-check'))[0].props['data-position']
    expect([first(24), first(12)]).toEqual([6, 3])
    expect(first(24)).toBe(first(24))
  })

  it('takes its look from the design copy (design/components.css, 12): the grid on night, a step larger from 360 px, the warning, the line and the quiet button', () => {
    // on night the word at the mono size and never broken, its number small, so 320 × 600 px fits
    expect(rule('.stratum--night .word-grid:not(.word-grid--input) .word-grid__list')).toContain('gap: var(--space-2);')
    expect(rule('.stratum--night .word-grid:not(.word-grid--input) .word-grid__item')).toContain('gap: var(--space-1)')
    const word = rule('.stratum--night .word-grid__word')
    expect(word).toContain('font-size: var(--text-mono)')
    expect(word).toContain('white-space: nowrap')
    // from 360 px (the grid 20rem wide or more) a step larger: the word at the body's size, its number at the label's
    const wide = '@container (min-width: 20rem)'
    expect(rule('.stratum--night .word-grid__word', wide)).toContain('font-size: var(--text-body)')
    expect(rule('.stratum--night .word-grid:not(.word-grid--input) .word-grid__num', wide)).toContain('font-size: var(--text-label)')
    // the warning's stressed words bold (its <strong>) with no underline (Q197), no colour of its own, on one line at 320 px (Q203)
    const warning = rule('.word-warning')
    expect(warning).toContain('white-space: nowrap')
    expect(warning).not.toContain('underline')
    expect(warning).not.toContain('color')
    // the line on 12 small and muted, no colour of its own
    expect(rule('.word-length__hint')).toContain('font-size: var(--text-small)')
    expect(rule('.word-length__hint')).toContain('color: var(--text-muted)')
    // the quiet button underlined, a 44 px target
    expect(rule('.word-length__swap')).toContain('min-height: var(--target)')
    expect(rule('.word-length__swap')).toContain('text-decoration: underline')
    // A's counts and C's toggle are gone
    for (const gone of ['.word-length', '.word-length .btn', '.word-length--foot', '.screen-foot .word-length--foot .btn']) expect(CSS).not.toContain(`\n${gone} {`)
  })

  it('has a play state for each count, and for the check of each count', () => {
    const route = (id: string) => STATES.find((s) => s.id === id)?.route
    for (const n of [24, 12]) {
      expect(route(`words-${n}`)).toBe(`/words/${n}`)
      expect(route(`words-check-${n}`)).toBe(`/words/${n}/confirm`)
    }
    const ids = STATES.filter((x) => x.id.startsWith('words-')).map((s) => s.id)
    expect(ids).toEqual(['words-24', 'words-12', 'words-check-24', 'words-check-12'])
    // before there is a wallet: no seed
    for (const s of STATES.filter((x) => x.id.startsWith('words-'))) expect(s.seed).toBeUndefined()
  })
})
