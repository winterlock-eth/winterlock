// Send's address book beside "To" and the address it holds (screens/recipients.tsx; design/components.css,
// 50), from Max's third notes of 15 Dec: the book's close button in three places, the box and the
// layer opening upward over the field's row, the picture of the address "To" holds inset by its
// ring so its outline lines up with the fields, and the three dots while a name is looked up; from
// the fourth, a close button on the naming step of a new address book entry.
import { readFileSync } from 'node:fs'
import { describe, expect, it, vi } from 'vitest'
import { BOOK_TEXTS, BookButton, BookNaming } from '../src/screens/recipients'

const COMPONENTS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8').replace(/\/\*[\s\S]*?\*\//g, '')
const SPRITE = readFileSync(new URL('../../design/icons.svg', import.meta.url), 'utf8')

/** The declarations of the design copy's rules whose selector list holds `selector`, joined. */
function ruleOf(selector: string): string {
  const found: string[] = []
  for (const m of COMPONENTS.matchAll(/([^{}]+)\{([^{}]*)\}/g)) if (m[1].split(',').map((x) => x.trim()).includes(selector)) found.push(m[2])
  return found.join(';')
}

type Node = { type: string; props: Record<string, unknown> & { children?: Node | Node[] } }
const button = (p: Partial<Parameters<typeof BookButton>[0]>) => BookButton({ open: false, controls: 'book', onToggle: vi.fn(), ...p }) as unknown as Node
const iconOf = (b: Node) => ((b.props.children as Node).props.children as Node).props.href as string

describe('the address book’s close button', () => {
  it('toggle: the book’s own button shows the cross while the book is open, its tip saying it closes it', () => {
    expect([iconOf(button({})), iconOf(button({ cross: true }))].map((h) => h.split('#')[1])).toEqual(['addr-book', 'addr-book'])
    const open = button({ open: true, cross: true })
    expect(iconOf(open).split('#')[1]).toBe('nav-close')
    expect(open.props).toMatchObject({ title: BOOK_TEXTS.close, 'aria-label': BOOK_TEXTS.button, 'aria-expanded': true, 'data-cross': '' })
    // without the toggle's option, open, it stays the book
    expect(button({ open: true }).props).toMatchObject({ title: BOOK_TEXTS.button, 'data-cross': undefined })
    expect(BOOK_TEXTS.close).toBe('Close the address book')
  })

  it('draws the cross from the sprite, two strokes, never state-no’s', () => {
    const cross = /<symbol id="nav-close" viewBox="0 0 24 24">([\s\S]*?)<\/symbol>/.exec(SPRITE)?.[1] ?? ''
    expect(cross).toContain('stroke-width="2"')
    const no = /<symbol id="state-no" viewBox="0 0 24 24">([\s\S]*?)<\/symbol>/.exec(SPRITE)?.[1]
    expect(cross).not.toBe(no)
  })

  it('corner and foot: a 44 px button on the first label’s line, or a row at the book’s foot under a rule', () => {
    expect(ruleOf('.recipient-book__head')).toMatch(/justify-content:\s*space-between/)
    expect(ruleOf('.recipient-book__foot')).toMatch(/min-height:\s*var\(--target\)/)
    expect(ruleOf('.recipient-book__foot')).toMatch(/border-top:\s*var\(--rule-w\) solid var\(--rule\)/)
  })
})

describe('the box and the layer open upward', () => {
  // Max, 15 Dec: "open the address book to the top not to the bottom, where I have to scroll"
  it('stand over the field’s row, their foot 4 px over it, clear of the screen’s bar when scrolled into view', () => {
    expect(ruleOf('.to-field')).toMatch(/position:\s*relative/)
    const book = ruleOf('.to-field > .recipient-book')
    expect(book).toMatch(/position:\s*absolute/)
    expect(book).toMatch(/bottom:\s*calc\(100% \+ var\(--space-1\)\)/)
    expect(book).toMatch(/overflow-y:\s*auto/)
    expect(book).toMatch(/scroll-margin-top:\s*calc\(var\(--screen-bar-h\) \+ var\(--space-2\)\)/)
    // the layer opens upward as the box does: no top of its own
    expect(ruleOf('.recipient-book--layer')).not.toMatch(/top:/)
  })
})

describe('the address “To” holds', () => {
  // Max, 15 Dec: "alligne the outline of the picture address with the rest on top and the name input
  // field - it is 1px off or more"
  it('insets its picture by the ring the picture draws outside its box, so the outline lines up with the fields', () => {
    const ring = /box-shadow:\s*0 0 0 (var\(--[\w-]+\))/.exec(ruleOf('.addr-pic'))?.[1]
    expect(ring).toBe('var(--rule-w)')
    const inset = ruleOf('.to-recipient > .addr-pic-row > .addr-pic')
    expect(inset).toMatch(new RegExp(`margin-block-start:\\s*${ring!.replace(/[()]/g, '\\$&')}`))
    expect(inset).toMatch(new RegExp(`margin-inline-start:\\s*${ring!.replace(/[()]/g, '\\$&')}`))
    // the fields' edge is the border inside their box, as wide as the ring
    expect(ruleOf('.input')).toMatch(/border:\s*var\(--rule-w\) solid/)
  })

  it('looks a name up with three dots lit in turn, still under reduced motion', () => {
    expect(ruleOf('.lookup-dots > span')).toMatch(/animation:\s*lookup-dot calc\(var\(--duration-light\) \* 4\)/)
    expect(COMPONENTS).toMatch(/@keyframes lookup-dot/)
    const reduced = [...COMPONENTS.matchAll(/@media \(prefers-reduced-motion: reduce\) \{([\s\S]*?)\n\}/g)].map((m) => m[1]).join('\n')
    expect(reduced).toMatch(/\.lookup-dots > span \{\s*animation: none;/)
  })
})

describe('cancelling a new address book entry', () => {
  // Max, 15 Dec: "I wanted actually a close option when adding a user and typing the name. so I
  // cancel the creation of a new address entry"
  const naming = (p: Partial<Parameters<typeof BookNaming>[0]>) => BookNaming({ name: 'Dave', onName: vi.fn(), onSave: vi.fn(), onCancel: vi.fn(), alike: false, ...p }) as unknown as Node
  const parts = (n: Node) => [n.props.children].flat().filter(Boolean) as Node[]
  const press = (field: Node, key: string) => {
    const e = { key, preventDefault: vi.fn() }
    ;(field.props.onKeyDown as (e: unknown) => void)(e)
    return e
  }

  it('closes the naming step by a cross at the row’s end, after Save, and saves nothing', () => {
    const onSave = vi.fn()
    const onCancel = vi.fn()
    const [field, save, close] = parts(naming({ onSave, onCancel }))
    expect([field, save].map((n) => n.props['data-testid'])).toEqual(['to-book-name', 'to-book-save'])
    expect(close.props).toMatchObject({ type: 'button', class: 'menu-button', 'data-testid': 'to-book-cancel', 'aria-label': BOOK_TEXTS.cancel, title: BOOK_TEXTS.cancel })
    expect(BOOK_TEXTS.cancel).toBe('Don’t add to address book')
    expect(iconOf(close).split('#')[1]).toBe('nav-close')
    ;(close.props.onClick as () => void)()
    expect(onCancel).toHaveBeenCalledTimes(1)
    expect(onSave).not.toHaveBeenCalled()
    // a 44 px button that never shrinks beside the field
    expect(ruleOf('.menu-button')).toMatch(/flex:\s*none/)
    expect(ruleOf('.menu-button')).toMatch(/min-width:\s*var\(--target\)/)
  })

  it('cancels on Escape as the cross does and saves on Enter, neither submitting Send’s form', () => {
    const onSave = vi.fn()
    const onCancel = vi.fn()
    const [field] = parts(naming({ onSave, onCancel }))
    expect(press(field, 'Escape').preventDefault).toHaveBeenCalled()
    expect([onCancel.mock.calls.length, onSave.mock.calls.length]).toEqual([1, 0])
    expect(press(field, 'Enter').preventDefault).toHaveBeenCalled()
    expect([onCancel.mock.calls.length, onSave.mock.calls.length]).toEqual([1, 1])
    // any other key types into the field
    expect(press(field, 'a').preventDefault).not.toHaveBeenCalled()
  })

  it('keeps the cross where a look-alike’s warning takes Save’s place, and Enter saves nothing then', () => {
    const onSave = vi.fn()
    const row = naming({ alike: true, onSave })
    expect(parts(row).map((n) => n.props['data-testid'])).toEqual(['to-book-name', 'to-book-cancel'])
    press(parts(row)[0], 'Enter')
    expect(onSave).not.toHaveBeenCalled()
  })
})
