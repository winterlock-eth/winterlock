// The app's own CSS (src/styles.css) and Send's field against the design system's spacing rules
// (design/README.md, "Spacing"): a gap from the space tokens between two items, and a rule only
// where it separates two of them, on night none under the last.

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'

const styles = readFileSync(new URL('../src/styles.css', import.meta.url), 'utf8')
const design = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
/** The declarations of the rule whose selector is `sel`, at the start of a line. */
const rule = (css: string, sel: string) => css.split(`\n${sel} {`)[1]?.split('}')[0] ?? null

describe('the spacing rules', () => {
  it('draws a key-value list’s rules between its pairs only, on night none under the last', () => {
    expect(rule(styles, '.kv > dd')).toMatch(/border-bottom: var\(--rule-w\) solid var\(--rule\)/)
    expect(rule(styles, '.stratum--night .kv > dd:last-child')).toMatch(/border-bottom: 0/)
  })

  it('rules Find your Safes’ entries only between two, none over the first', () => {
    expect(rule(styles, '.found,\n.answer')).not.toMatch(/border/)
    expect(rule(styles, ':is(.found, .answer) + :is(.found, .answer)')).toMatch(/border-top: var\(--rule-w\) solid var\(--rule\)/)
  })

  it('keeps 8 px between a queue’s entry and its Hide, and between “To” and the address book’s button', () => {
    expect(rule(styles, '.list > li.entry')).toMatch(/gap: var\(--space-2\)/)
    expect(rule(design, '.to-field')).toMatch(/gap: var\(--space-2\)/)
  })
})
