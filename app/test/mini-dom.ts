// A small DOM for the tests that render preact into one (test/account-menu-over.test.ts). The suite
// runs in Node with no jsdom or happy-dom, and adds no dependency for one. It has what preact's
// render and the screens rendered need, and what a test drives them with:
//   - nodes, elements and text, attributes, a class list, style, and the selectors the screens and
//     tests use: a tag or *, .class, #id, [attr] and [attr="value"], compounds of them, a
//     descendant combinator and lists;
//   - events: capture, target and bubble, stopPropagation, preventDefault, composedPath, and the
//     handler properties (onclick, …) by which preact listens in lower case;
//   - focus: focus() on what can take it, never inside an inert element, blur and focusout on the
//     element left, then focus and focusin on the one reached, each with its relatedTarget, and the
//     document's activeElement; `tab()`, the next element in Tab's order, as a browser moves it.
// Nothing is laid out: no sizes, scrolling or styles computed.

const HTML = 'http://www.w3.org/1999/xhtml'

type Listener = { f: (e: DomEvent) => void; capture: boolean }

/** An event as dispatched here; the fields a test sets (key, relatedTarget) are copied onto it. */
export class DomEvent {
  target: MiniNode | null = null
  currentTarget: MiniNode | null = null
  defaultPrevented = false
  stopped = false
  path: MiniNode[] = []
  readonly bubbles: boolean
  [k: string]: unknown
  constructor(
    readonly type: string,
    init: { bubbles?: boolean; [k: string]: unknown } = {},
  ) {
    this.bubbles = !!init.bubbles
    Object.assign(this, init)
  }
  preventDefault() {
    this.defaultPrevented = true
  }
  stopPropagation() {
    this.stopped = true
  }
  stopImmediatePropagation() {
    this.stopped = true
  }
  composedPath() {
    return this.path
  }
}

export class MiniNode {
  parentNode: MiniNode | null = null
  childNodes: MiniNode[] = []
  private listeners = new Map<string, Listener[]>()
  constructor(readonly ownerDocument: MiniDocument | null) {}
  get firstChild() {
    return this.childNodes[0] ?? null
  }
  get lastChild() {
    return this.childNodes[this.childNodes.length - 1] ?? null
  }
  get nextSibling(): MiniNode | null {
    const p = this.parentNode
    return p ? (p.childNodes[p.childNodes.indexOf(this) + 1] ?? null) : null
  }
  get previousSibling(): MiniNode | null {
    const p = this.parentNode
    return p ? (p.childNodes[p.childNodes.indexOf(this) - 1] ?? null) : null
  }
  get parentElement(): MiniElement | null {
    return this.parentNode instanceof MiniElement ? this.parentNode : null
  }
  get isConnected(): boolean {
    let n: MiniNode | null = this
    while (n.parentNode) n = n.parentNode
    return n instanceof MiniDocument
  }
  insertBefore<T extends MiniNode>(node: T, ref: MiniNode | null): T {
    node.parentNode?.removeChild(node)
    const at = ref ? this.childNodes.indexOf(ref) : -1
    if (at < 0) this.childNodes.push(node)
    else this.childNodes.splice(at, 0, node)
    node.parentNode = this
    return node
  }
  appendChild<T extends MiniNode>(node: T): T {
    return this.insertBefore(node, null)
  }
  removeChild<T extends MiniNode>(node: T): T {
    const at = this.childNodes.indexOf(node)
    if (at >= 0) this.childNodes.splice(at, 1)
    node.parentNode = null
    const doc = this.ownerDocument ?? (this as unknown as MiniDocument)
    // a focused element taken out of the page leaves focus on the body, as a browser does
    if (doc.activeElement && node.contains(doc.activeElement)) doc.activeElement = doc.body
    return node
  }
  remove() {
    this.parentNode?.removeChild(this)
  }
  contains(node: MiniNode | null): boolean {
    for (let n = node; n; n = n.parentNode) if (n === this) return true
    return false
  }
  get textContent(): string {
    return this.childNodes.map((c) => c.textContent).join('')
  }
  addEventListener(type: string, f: (e: DomEvent) => void, opts?: boolean | { capture?: boolean }) {
    const capture = typeof opts === 'boolean' ? opts : !!opts?.capture
    const all = this.listeners.get(type) ?? []
    if (!all.some((l) => l.f === f && l.capture === capture)) all.push({ f, capture })
    this.listeners.set(type, all)
  }
  removeEventListener(type: string, f: (e: DomEvent) => void, opts?: boolean | { capture?: boolean }) {
    const capture = typeof opts === 'boolean' ? opts : !!opts?.capture
    this.listeners.set(
      type,
      (this.listeners.get(type) ?? []).filter((l) => !(l.f === f && l.capture === capture)),
    )
  }
  /** Capture from the top down to the target, the target, then bubbling up where the event does. */
  dispatchEvent(e: DomEvent): boolean {
    const path: MiniNode[] = []
    for (let n: MiniNode | null = this; n; n = n.parentNode) path.push(n)
    e.target = this
    e.path = path
    const fire = (n: MiniNode, capture: boolean) => {
      for (const l of [...(n.listeners.get(e.type) ?? [])]) {
        if (l.capture !== capture || e.stopped) continue
        e.currentTarget = n
        l.f.call(n, e)
      }
    }
    for (let i = path.length - 1; i > 0 && !e.stopped; i--) fire(path[i], true)
    if (!e.stopped) fire(this, true)
    if (!e.stopped) fire(this, false)
    if (e.bubbles) for (let i = 1; i < path.length && !e.stopped; i++) fire(path[i], false)
    e.currentTarget = null
    return !e.defaultPrevented
  }
}

export class MiniText extends MiniNode {
  readonly nodeType = 3
  constructor(
    doc: MiniDocument,
    public data: string,
  ) {
    super(doc)
  }
  get textContent() {
    return this.data
  }
}

/** One compound selector: a tag, classes, an id and attributes. */
type Compound = { tag?: string; classes: string[]; id?: string; attrs: [string, string | undefined][] }

function parseCompound(s: string): Compound {
  const c: Compound = { classes: [], attrs: [] }
  const re = /^([a-zA-Z][\w-]*|\*)|\.([\w-]+)|#([\w-]+)|\[([\w-]+)(?:="([^"]*)")?\]/g
  let m: RegExpExecArray | null
  let read = 0
  while ((m = re.exec(s))) {
    if (m.index !== read) break
    read = re.lastIndex
    if (m[1]) c.tag = m[1] === '*' ? undefined : m[1].toLowerCase()
    else if (m[2]) c.classes.push(m[2])
    else if (m[3]) c.id = m[3]
    else c.attrs.push([m[4].toLowerCase(), m[5]])
  }
  if (read !== s.length) throw new Error(`mini-dom: selector "${s}" isn't one it reads`)
  return c
}

function matchesCompound(el: MiniElement, c: Compound): boolean {
  if (c.tag && el.localName !== c.tag) return false
  if (c.id && el.getAttribute('id') !== c.id) return false
  if (c.classes.some((k) => !el.classList.contains(k))) return false
  return c.attrs.every(([name, value]) => (value === undefined ? el.hasAttribute(name) : el.getAttribute(name) === value))
}

function matchesSelector(el: MiniElement, selector: string): boolean {
  return selector.split(',').some((one) => {
    const parts = one.trim().split(/\s+/).map(parseCompound)
    if (!matchesCompound(el, parts[parts.length - 1])) return false
    // each part before the last, on an ancestor, in order
    let at: MiniElement | null = el.parentElement
    for (let i = parts.length - 2; i >= 0; i--) {
      while (at && !matchesCompound(at, parts[i])) at = at.parentElement
      if (!at) return false
      at = at.parentElement
    }
    return true
  })
}

/** What can take focus: a link with an href, a button, a field, a summary, or an element with a tab
 * index; not disabled, not hidden, in the page and in nothing inert. `tabbable`: in Tab's order too
 * (no negative tab index). */
function focusable(el: MiniElement, tabbable: boolean): boolean {
  if (!el.isConnected) return false
  for (let n: MiniElement | null = el; n; n = n.parentElement) if (n.inert || n.hasAttribute('hidden')) return false
  const index = el.getAttribute('tabindex')
  if (index !== null) return !tabbable || Number(index) >= 0
  if (el.hasAttribute('disabled')) return false
  return (el.localName === 'a' && el.hasAttribute('href')) || ['button', 'input', 'select', 'textarea', 'summary'].includes(el.localName)
}

/** The class list, over the class attribute. */
class ClassList {
  constructor(private el: MiniElement) {}
  private get list() {
    return (this.el.getAttribute('class') ?? '').split(/\s+/).filter(Boolean)
  }
  contains(k: string) {
    return this.list.includes(k)
  }
  add(...k: string[]) {
    this.el.setAttribute('class', [...new Set([...this.list, ...k])].join(' '))
  }
  remove(...k: string[]) {
    this.el.setAttribute('class', this.list.filter((x) => !k.includes(x)).join(' '))
  }
  toggle(k: string, on = !this.contains(k)) {
    if (on) this.add(k)
    else this.remove(k)
    return on
  }
}

class Style {
  [k: string]: unknown
  setProperty(name: string, value: string) {
    this[name] = value
  }
  removeProperty(name: string) {
    delete this[name]
  }
  getPropertyValue(name: string) {
    return (this[name] as string | undefined) ?? ''
  }
}

export class MiniElement extends MiniNode {
  readonly nodeType = 1
  readonly style = new Style()
  /** an inert element and what is in it take no focus (focusable) */
  inert = false
  private attrs = new Map<string, string>()
  constructor(
    doc: MiniDocument,
    readonly localName: string,
    readonly namespaceURI: string,
  ) {
    super(doc)
  }
  get tagName() {
    return this.localName.toUpperCase()
  }
  get attributes() {
    return [...this.attrs].map(([name, value]) => ({ name, value }))
  }
  setAttribute(name: string, value: unknown) {
    this.attrs.set(this.namespaceURI === HTML ? name.toLowerCase() : name, String(value))
  }
  getAttribute(name: string) {
    return this.attrs.get(this.namespaceURI === HTML ? name.toLowerCase() : name) ?? null
  }
  hasAttribute(name: string) {
    return this.getAttribute(name) !== null
  }
  removeAttribute(name: string) {
    this.attrs.delete(this.namespaceURI === HTML ? name.toLowerCase() : name)
  }
  get classList() {
    return new ClassList(this)
  }
  get children(): MiniElement[] {
    return this.childNodes.filter((c): c is MiniElement => c instanceof MiniElement)
  }
  matches(selector: string) {
    return matchesSelector(this, selector)
  }
  closest(selector: string): MiniElement | null {
    for (let n: MiniElement | null = this; n; n = n.parentElement) if (n.matches(selector)) return n
    return null
  }
  querySelectorAll(selector: string): MiniElement[] {
    // this element's own children alone
    if (selector.startsWith(':scope > ')) return this.children.filter((c) => matchesSelector(c, selector.slice(9)))
    const out: MiniElement[] = []
    const walk = (n: MiniNode) => {
      for (const c of n.childNodes) {
        if (!(c instanceof MiniElement)) continue
        if (c.matches(selector)) out.push(c)
        walk(c)
      }
    }
    walk(this)
    return out
  }
  querySelector(selector: string) {
    return this.querySelectorAll(selector)[0] ?? null
  }
  /** a canvas with nothing to draw on (design/visuals/paid.js) */
  getContext() {
    return null
  }
  focus() {
    const doc = this.ownerDocument!
    if (!focusable(this, false) || doc.activeElement === this) return
    const left = doc.activeElement
    // while focus moves, the body has it, as in a browser
    doc.activeElement = doc.body
    if (left && left !== doc.body) {
      left.dispatchEvent(new DomEvent('blur', { relatedTarget: this }))
      left.dispatchEvent(new DomEvent('focusout', { bubbles: true, relatedTarget: this }))
    }
    doc.activeElement = this
    this.dispatchEvent(new DomEvent('focus', { relatedTarget: left }))
    this.dispatchEvent(new DomEvent('focusin', { bubbles: true, relatedTarget: left }))
  }
  blur() {
    const doc = this.ownerDocument!
    if (doc.activeElement !== this) return
    doc.activeElement = doc.body
    this.dispatchEvent(new DomEvent('blur', { relatedTarget: null }))
    this.dispatchEvent(new DomEvent('focusout', { bubbles: true, relatedTarget: null }))
  }
  click() {
    this.dispatchEvent(new DomEvent('click', { bubbles: true }))
  }
}

// The handler properties of a browser's elements: preact listens for `onClick` as `click` only where
// `onclick` is one (lib: diff/props.js).
for (const name of ['click', 'keydown', 'keyup', 'input', 'change', 'submit', 'focus', 'blur', 'pointerdown', 'pointerup', 'pointercancel', 'pointerleave', 'mousedown', 'toggle', 'load', 'error', 'scroll', 'contextmenu', 'animationend', 'copy'])
  Object.defineProperty(MiniElement.prototype, `on${name}`, { value: null, writable: true })

export class MiniDocument extends MiniNode {
  readonly nodeType = 9
  readonly documentElement: MiniElement
  readonly body: MiniElement
  activeElement: MiniElement | null = null
  visibilityState = 'visible'
  constructor() {
    super(null)
    this.documentElement = this.appendChild(new MiniElement(this, 'html', HTML))
    this.body = this.documentElement.appendChild(new MiniElement(this, 'body', HTML))
    this.activeElement = this.body
  }
  createElement(tag: string) {
    return new MiniElement(this, tag.toLowerCase(), HTML)
  }
  createElementNS(ns: string, tag: string) {
    return new MiniElement(this, tag, ns)
  }
  createTextNode(text: string) {
    return new MiniText(this, String(text))
  }
  querySelectorAll(selector: string) {
    return this.documentElement.querySelectorAll(selector)
  }
  querySelector(selector: string) {
    return this.documentElement.querySelector(selector)
  }
  /** Moves focus to the next element in Tab's order after the one that has it, as a browser does;
   * the last one's next is the first. */
  tab() {
    const order = this.documentElement.querySelectorAll('*').filter((el) => focusable(el, true))
    const next = order[(order.indexOf(this.activeElement as MiniElement) + 1) % order.length]
    next?.focus()
    return next
  }
}
