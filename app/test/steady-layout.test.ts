// What keeps a screen steady (22 Dec): a flow's action in the screen's one foot, the submitting
// strip over the back control, the slim scrollbar over the side space, a screen opened at its top,
// a token's page that fits. Screens are rendered into a small DOM; the looks are read from the
// design copy (design/components.css) and the app's own rules (src/styles.css).
import { readFileSync } from 'node:fs'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { SafeCheckButton, SafeField } from '../src/screens/safe-ask'
import { WordsScreen } from '../src/screens/recovery-words'
import { HeaderExtra, HeaderStrip, Screen, ScreenFoot } from '../src/ui'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const read = (path: string) => readFileSync(new URL(path, import.meta.url), 'utf8')
const css = read('../../design/components.css')
const styles = read('../src/styles.css')
const rule = (sheet: string, selector: string) => {
  const at = sheet.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return sheet.slice(at, sheet.indexOf('}', at))
}

let root: MiniElement
beforeEach(() => {
  const doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/safe/1/0x0000000000000000000000000000000000001234/activity' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.body.appendChild(doc.createElement('div'))
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})
const show = (v: unknown) => act(() => render(v as never, root as never))
const kids = (sel: string) => [...root.querySelector(sel)!.childNodes].filter((n) => (n as MiniElement).getAttribute) as MiniElement[]
const classOf = (e: MiniElement) => String(e.getAttribute('class')).split(' ')[0]

describe('the submitting strip over the back bar (Max: “put it on top of the "back" bar”)', () => {
  const strip = h('div', { class: 'submit-strip' })
  const screen = (props: object, extra: unknown) => h(HeaderExtra.Provider, { value: extra as never }, h(HeaderStrip.Provider, { value: strip as never }, h(Screen, { title: 'A screen', ...props } as never)))

  it('where the back control stands in the row (a token’s page): over the row', async () => {
    await show(screen({ back: '/' }, null))
    expect(kids('.screen-bar').map(classOf)).toEqual(['submit-strip', 'screen-bar__row'])
  })

  it('under the account’s row (Activity): over the back control and the title', async () => {
    await show(screen({ back: '/' }, h('div', { class: 'switcher' })))
    expect(kids('.screen-bar').map(classOf)).toEqual(['screen-bar__row', 'submit-strip', 'screen-head'])
  })

  it('on Home, which has no back control: last in the bar, under the site bar', async () => {
    await show(screen({ switcher: true }, h('div', { class: 'switcher' })))
    expect(kids('.screen-bar').map(classOf)).toEqual(['screen-bar__row', 'submit-strip'])
  })
})

describe('a flow’s action stands in the screen’s foot (Max: “make the CTA buttons stick to the bottom”)', () => {
  it('one foot, the body’s last part, with the step bar under the action', async () => {
    await show(h(WordsScreen, { start: 24 }))
    const last = kids('.screen').at(-1)!.childNodes.at(-1) as MiniElement
    expect(classOf(last)).toBe('screen-foot')
    expect(root.querySelectorAll('.screen-foot')).toHaveLength(1)
    expect(last.querySelector('[data-testid="words-written"]')).not.toBeNull()
    expect(last.querySelector('.step-bar')).not.toBeNull()
  })

  it('Check, on Add a Safe’s first screen, submits the address’s form from the foot', async () => {
    await show(
      h('div', null, h(SafeField, { id: 'join-form', label: 'Enter Safe address', draft: '', onDraft: () => {}, named: false, onCheck: () => {} }), h(ScreenFoot, null, h(SafeCheckButton, { named: false, form: 'join-form' }))),
    )
    const checks = root.querySelectorAll('[data-testid="join-check"]')
    expect(checks).toHaveLength(1)
    expect(checks[0].getAttribute('type')).toBe('submit')
    expect(checks[0].getAttribute('form')).toBe(root.querySelector('form')!.getAttribute('id'))
  })

  it('each flow’s screen keeps its action there', () => {
    for (const [file, ids] of Object.entries({
      'own-words': ['words-show'],
      'restore-wallet': ['restore-find', 'restore-go', 'restore-create', 'restore-again', 'restore-finish'],
      security: ['password-change-submit'],
      lock: ['password-set'],
      passkey: ['lock-choice-passkey', 'lock-choice-password'],
      'setup-review': ['wallet-confirm'],
      receive: ['receive-done'],
    })) {
      const feet = [...read(`../src/screens/${file}.tsx`).matchAll(/<ScreenFoot[\s\S]*?<\/ScreenFoot>/g)].map((m) => m[0]).join('\n')
      for (const id of ids) expect(feet, id).toContain(`"${id}"`)
    }
    // the words' screens take their buttons from the setup, Security or the catalog
    for (const slot of ['foot', 'next', 'again']) expect(read('../src/screens/recovery-words.tsx')).toContain(`<ScreenFoot testid="words-actions">{props.${slot}}</ScreenFoot>`)
  })

  it('at the panel’s foot on a short screen, stuck there on a long one; what takes focus scrolls clear of it', () => {
    expect(rule(css, '.screen-foot')).toMatch(/position: sticky;[\s\S]*bottom: 0;[\s\S]*margin-top: auto;/)
    expect(css).toMatch(/html:has\(\.screen-foot\),\n\.bar-sheet--full \{\s+scroll-padding-bottom: var\(--screen-foot-stuck, 0\);/)
    expect(rule(styles, '.body :is(form, .panel):has(> .screen-foot)')).toContain('flex: 1 0 auto;')
  })
})

describe('nothing moves as a screen loads or scrolls', () => {
  it('the scrollbar 4 px over the page’s side space, from tokens, the page as wide with it as without', () => {
    expect(rule(css, 'body.stratum--night ::-webkit-scrollbar')).toMatch(/width: var\(--space-1\);\s+height: var\(--space-1\);/)
    expect(css).toMatch(/::-webkit-scrollbar-thumb \{\s+border-radius: var\(--radius-round\);\s+background: var\(--rule-field\);/)
    expect(rule(css, 'body.stratum--night .bar-sheet--full > .bar-sheet__body')).toContain('width: 100vw;')
    // set beside the ::-webkit pseudo-elements it would turn them off
    expect(css.match(/scrollbar-width: thin;/g)).toHaveLength(1)
    expect(css.slice(css.indexOf('@supports not selector(::-webkit-scrollbar)'))).toContain('scrollbar-width: thin;')
  })

  it('a route opens at its top, at once (the page scrolls smoothly by itself), in the app and on the play page', () => {
    expect(read('../src/main.tsx')).toMatch(/const change = \(\) => \{[\s\S]*?\n\s+scrollTo\(\{ top: 0, behavior: 'instant' \}\)/)
    expect(read('../src/play/catalog.tsx')).toMatch(/const navigate = \(\) => \{[\s\S]*?scrollTo\(\{ top: 0, behavior: 'instant' \}\)/)
  })

  it('a token’s page: its foot at the panel’s foot, its parts closer, "Exact amount" in columns of its own', () => {
    expect(rule(css, '.token-foot')).toContain('margin-top: auto;')
    expect(rule(css, '.token-facts > .token-facts__exact')).toContain('grid-template-columns: max-content minmax(0, 1fr);')
    expect(rule(styles, '.body:has(> .token-facts)')).toContain('gap: var(--space-3);')
  })

  it('facts beside a list of networks: the body’s gap between their words, not three spaces added up', () => {
    expect(rule(css, '.tx-facts + .list')).toContain('margin-block: calc(-1 * var(--space-3));')
    expect(rule(css, '.tx-facts:has(+ .list) > .tx-facts__group:last-child')).toContain('padding-block-end: 0;')
    expect(rule(css, '.list + .tx-facts > .tx-facts__group:first-child')).toContain('padding-block-start: 0;')
  })
})
