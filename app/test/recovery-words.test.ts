// Setup's recovery words in the catalog (screens/recovery-words.tsx; #274 and #279): 24 words by
// default, numbered, with a switch to 12 in three looks, the hint on 12 between the words and the
// switch, and the check a word at a time; the play states that show them. Nothing here renders
// preact: the hooks are a first render's, so the screens are called as functions and their trees
// walked, the Screen and its foot kept as nodes.

import { readFileSync } from 'node:fs'
import { describe, expect, it, vi } from 'vitest'
import { STATES } from '../src/play/states'
import { SAMPLE_WORDS, WORD_LOOKS, WORD_TEXTS, WordCheckScreen, WordsScreen, type WordCount, type WordLook, wordsRoute } from '../src/screens/recovery-words'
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

const words = (look: WordLook, start: WordCount) => expand(WordsScreen({ look, start })) as Node
/** The body's parts in order, by what they are. */
const parts = (screen: Node) =>
  kids(screen).map((n) => {
    const node = n as Node
    if (node.type === ScreenFoot) return 'foot'
    const id = node.props['data-testid']
    if (id) return String(id)
    if (classed('actions')(node)) return 'actions'
    if (classed('sr-only')(node)) return 'said'
    return String(node.type)
  })

/** The BIP-39 English list, from the core (core/src/wordlist.rs). */
const BIP39 = new Set(readFileSync(new URL('../../core/src/wordlist.rs', import.meta.url), 'utf8').match(/"[a-z]+"/g)!.map((w) => w.slice(1, -1)))

describe('the recovery words', () => {
  it('reads the route: the look, the count and the check, A and 24 where it names neither', () => {
    expect(wordsRoute(['words', 'b', '12'])).toEqual({ look: 'b', count: 12, check: false })
    expect(wordsRoute(['words', 'c', '24', 'confirm'])).toEqual({ look: 'c', count: 24, check: true })
    expect(wordsRoute(['words'])).toEqual({ look: 'a', count: 24, check: false })
    expect(wordsRoute(['words', 'x', '18'])).toEqual({ look: 'a', count: 24, check: false })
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

  it('shows the words numbered from 01, in DM Mono’s classes, the title naming the count', () => {
    for (const look of WORD_LOOKS)
      for (const n of [24, 12] as const) {
        const s = words(look, n)
        expect(s.type).toBe(Screen)
        expect(s.props.title).toBe(`Your ${n} words`)
        expect(s.props.data).toEqual({ look, count: String(n) })
        const items = find(s, classed('word-grid__item'))
        expect(items).toHaveLength(n)
        expect(items.map((i) => text(find(i, classed('word-grid__num'))[0]))).toEqual(SAMPLE_WORDS[n].map((_, i) => String(i + 1).padStart(2, '0')))
        expect(items.map((i) => text(find(i, classed('word-grid__word'))[0]))).toEqual(SAMPLE_WORDS[n])
        // the setup's steps, at the words' step, named for the count
        expect(s.props.steps).toMatchObject({ at: 1, steps: ['Choose a password', `Your ${n} words`, 'Check your words', 'Your Winterlock Wallet'] })
      }
  })

  it('A: the two counts above the words, the one shown pressed, the hint between them on 12', () => {
    expect(parts(words('a', 24))).toEqual(['p', 'said', 'word-length', 'words', 'actions'])
    expect(parts(words('a', 12))).toEqual(['p', 'said', 'word-length', 'word-hint', 'words', 'actions'])
    for (const n of [24, 12] as const) {
      const sw = find(words('a', n), testid('word-length'))[0]
      expect(sw.props.class).toBe('word-length')
      expect(sw.props.role).toBe('group')
      expect(sw.props['aria-label']).toBe('How many words')
      const choices = find(sw, (x) => x.type === 'button')
      expect(choices.map(text)).toEqual(['24 words', '12 words'])
      expect(choices.map((c) => c.props['aria-pressed'])).toEqual([n === 24, n === 12])
      expect(choices.every(classed('btn--quiet'))).toBe(true)
    }
  })

  it('B: one quiet button under the words naming the other count, the hint between them on 12', () => {
    expect(parts(words('b', 24))).toEqual(['p', 'said', 'words', 'word-swap', 'actions'])
    expect(parts(words('b', 12))).toEqual(['p', 'said', 'words', 'word-hint', 'word-swap', 'actions'])
    expect(text(find(words('b', 24), testid('word-swap'))[0])).toBe('Use 12 words instead')
    expect(text(find(words('b', 12), testid('word-swap'))[0])).toBe('Use 24 words instead')
    expect(find(words('b', 24), testid('word-swap'))[0].props.class).toBe('word-length__swap')
  })

  it('C: the toggle in the foot beside the next step, the numbers alone with “words” said; the hint the foot’s first line on 12', () => {
    expect(parts(words('c', 24))).toEqual(['p', 'said', 'words', 'foot'])
    for (const n of [24, 12] as const) {
      const foot = kids(words('c', n)).find((x) => (x as Node).type === ScreenFoot) as Node
      expect(kids(foot).map((x) => String((x as Node).props['data-testid']))).toEqual(n === 12 ? ['word-hint', 'word-length', 'words-written'] : ['word-length', 'words-written'])
      const sw = find(foot, testid('word-length'))[0]
      expect(sw.props.class).toBe('word-length word-length--foot')
      expect(find(sw, (x) => x.type === 'button').map(text)).toEqual(['24 words', '12 words'])
      expect(find(sw, classed('sr-only')).map(text)).toEqual([' words', ' words'])
      expect(find(foot, testid('words-written'))[0].props.class).toBe('btn btn--primary')
    }
  })

  it('says what must be said in a short lead over the words: in order, the only way back in, never into a site', () => {
    expect(WORD_TEXTS.lead).toBe('Write them down in order: your only way back in. Never type them into a site.')
    for (const look of WORD_LOOKS) for (const n of [24, 12] as const) expect(text(kids(words(look, n))[0])).toBe(WORD_TEXTS.lead)
  })

  it('says the hint only on 12, in plain words: what each count holds', () => {
    expect(WORD_TEXTS.hint).toBe('12 words: 128\u00a0bits, less secure than 24 (256\u00a0bits).')
    for (const look of WORD_LOOKS) {
      expect(find(words(look, 24), testid('word-hint'))).toEqual([])
      const hint = find(words(look, 12), testid('word-hint'))
      expect(hint.map(text)).toEqual([WORD_TEXTS.hint])
      expect(hint[0].props.class).toBe('word-length__hint')
    }
    // the live region is there from the first render, empty until a switch
    for (const look of WORD_LOOKS) expect(find(words(look, 24), (x) => x.props['aria-live'] === 'polite').map(text)).toEqual([''])
  })

  it('goes on to the check of the same count and look', () => {
    expect(find(words('b', 12), testid('words-written'))[0].props.href).toBe('#/words/b/12/confirm')
    expect(find(words('c', 24), testid('words-written'))[0].props.href).toBe('#/words/c/24/confirm')
  })

  it('checks three of the words, a word at a time, each among four of the person’s own', () => {
    for (const n of [24, 12] as const) {
      const s = expand(WordCheckScreen({ look: 'b', count: n })) as Node
      expect(s.props.title).toBe('Check your words')
      expect(s.props.back).toBe(`/words/b/${n}`)
      expect(s.props.steps).toMatchObject({ at: 2 })
      const check = find(s, classed('word-check'))[0]
      const at = Number(check.props['data-position'])
      expect(text(find(check, classed('word-check__ask'))[0])).toBe(`Word #${at} , 1 of 3`)
      const choices = find(check, classed('word-check__choice')).map(text)
      expect(choices).toHaveLength(4)
      expect(choices).toContain(SAMPLE_WORDS[n][at - 1])
      for (const c of choices) expect(SAMPLE_WORDS[n]).toContain(c)
    }
    // the same questions on each visit, so a state shows the same screen
    const first = (n: WordCount) => find(expand(WordCheckScreen({ look: 'a', count: n })), classed('word-check'))[0].props['data-position']
    expect([first(24), first(12)]).toEqual([6, 3])
    expect(first(24)).toBe(first(24))
  })

  it('takes its look from the design copy (design/components.css, 12): the grid on night, the switch, the hint, the quiet button and the foot’s toggle', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const rule = (selector: string) => {
      const at = css.indexOf(`\n${selector} {`)
      expect(at, selector).toBeGreaterThan(-1)
      return css.slice(at, css.indexOf('}', at))
    }
    // A: the table switch's look, a 44 px target, --space-7 of it seen, the count shown lit and underlined
    expect(rule('.word-length .btn')).toContain('border-block-width: calc((var(--target) - var(--space-7)) / 2)')
    expect(rule('.word-length .btn')).toContain('color: var(--text-muted)')
    expect(rule('.word-length .btn[aria-pressed="true"]')).toContain('background-color: var(--light-pass)')
    expect(rule('.word-length .btn[aria-pressed="true"]')).toContain('box-shadow: inset 0 calc(-1 * var(--rule-w-strong)) 0 currentColor')
    // the hint small and muted, no colour of its own
    expect(rule('.word-length__hint')).toContain('font-size: var(--text-small)')
    expect(rule('.word-length__hint')).toContain('color: var(--text-muted)')
    // B: a quiet underlined button, a 44 px target
    expect(rule('.word-length__swap')).toContain('min-height: var(--target)')
    expect(rule('.word-length__swap')).toContain('text-decoration: underline')
    // C: outlined in the field's edge, at the foot's 56 px, not grown to the foot's width, the foot at the panel's foot
    expect(rule('.word-length--foot')).toContain('border: var(--rule-w) solid var(--rule-field)')
    expect(rule('.screen-foot .word-length--foot .btn')).toContain('min-height: calc(var(--action-disc) - 2 * var(--rule-w))')
    expect(rule('.screen-foot > .word-length.word-length--foot')).toContain('flex: none')
    expect(rule('.screen-foot:has(> .word-length--foot)')).toContain('margin-top: auto')
    // on night three columns of eight, the word at the mono size and never broken, so the screen fits 600 px
    const grid = rule('.stratum--night .word-grid:not(.word-grid--input) .word-grid__list')
    expect(grid).toContain('grid-template-columns: repeat(3, minmax(0, 1fr))')
    expect(grid).toContain('gap: var(--space-2);')
    expect(rule('.stratum--night .word-grid:not(.word-grid--input) .word-grid__item')).toContain('gap: var(--space-1)')
    const word = rule('.stratum--night .word-grid__word')
    expect(word).toContain('font-size: var(--text-mono)')
    expect(word).toContain('white-space: nowrap')
  })

  it('has a play state for each look and count, and for the check of each count', () => {
    const route = (id: string) => STATES.find((s) => s.id === id)?.route
    for (const look of WORD_LOOKS) for (const n of [24, 12]) expect(route(`words-${look}-${n}`)).toBe(`/words/${look}/${n}`)
    expect(route('words-check-24')).toBe('/words/a/24/confirm')
    expect(route('words-check-12')).toBe('/words/a/12/confirm')
    // before there is a wallet: no seed
    for (const s of STATES.filter((x) => x.id.startsWith('words-'))) expect(s.seed).toBeUndefined()
  })
})
