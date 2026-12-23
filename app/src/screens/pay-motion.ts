// How one screen of a payment gives way to the next, as options (src/pay-tries.ts; the wallet sets
// none yet): Send's review to the payment's screen, and a site's review to the submitting strip.
// Decoration only, never waited for: the screen that follows is there, whole and up to date, from
// the first frame. What was there before stays as a picture of itself, a copy no one can press, tab
// to or hear, that fades, folds or lets its characters go; until it is gone a clear layer takes the
// presses, so a second press does nothing. The motion ends at once, with the screen as it is, where
// what it leads to goes away first (a payment that failed before it was saved). With reduced motion
// there is none. Times and curves are the design system's tokens (design/components.css, 53 and 60).

import type { PaidFrom } from '../../../design/visuals/paid.js'
import { charsOf, rgbOf } from '../../../design/visuals/paid.js'
import { PAY_TRIES } from '../pay-tries'
import { pictureOf } from './paid-picture'

type Box = { left: number; top: number; width: number; height: number }

export const reducedMotion = () => matchMedia('(prefers-reduced-motion: reduce)').matches

const token = (name: string) => getComputedStyle(document.documentElement).getPropertyValue(name).trim()

/** A duration token in milliseconds: "600ms" or, as a build may write it, ".6s". */
function msOf(name: string): number {
  const v = token(name)
  return v.endsWith('ms') ? parseFloat(v) : parseFloat(v) * 1000
}

let running: { stop: () => void } | null = null

/** Ends the motion there is, with the screen as it is. */
export const endMotion = () => running?.stop()

const q = <T extends Element = HTMLElement>(at: ParentNode, css: string) => at.querySelector<T>(css)

/** The box of an element's words, not of its line. */
function wordsBox(el: Element): DOMRect {
  const r = document.createRange()
  r.selectNodeContents(el)
  return r.getBoundingClientRect()
}

/** `el` as it looks now, in a box of its own at `box` over or under the page: a copy without ids
 * or test ids, inert, scrolled as `scrolled` was. */
function pictureOfScreen(el: HTMLElement, box: Box, scrolled: number, where: 'over' | 'under'): HTMLElement {
  const copy = el.cloneNode(true) as HTMLElement
  for (const e of [copy, ...copy.querySelectorAll('*')]) for (const a of ['id', 'for', 'role', 'data-testid']) e.removeAttribute(a)
  const frame = document.createElement('div')
  frame.className = `leaving leaving--${where} stratum--night${where === 'over' ? ' stratum--grain' : ''}`
  frame.setAttribute('aria-hidden', 'true')
  frame.inert = true
  Object.assign(frame.style, { left: `${box.left}px`, top: `${box.top}px`, width: `${box.width}px`, height: `${box.height}px` })
  frame.append(copy)
  document.body.append(frame)
  frame.scrollTop = scrolled
  return frame
}

/** A motion's own parts: elements it adds and animations it starts, all gone once `stop` is called. */
function motion() {
  const added: Element[] = []
  const moving: Animation[] = []
  const hidden: HTMLElement[] = []
  let over = false
  const m = {
    add<T extends Element>(el: T): T {
      added.push(el)
      return el
    },
    /** a move on the system's one soft ease; what only fades, evenly */
    move(el: Element, frames: PropertyIndexedKeyframes, duration: string, o: KeyframeAnimationOptions = {}) {
      const fades = Object.keys(frames).every((k) => k === 'opacity' || k === 'color')
      const a = el.animate(frames, { duration: msOf(duration), easing: token(fades ? '--ease-light' : '--ease'), fill: 'both', ...o })
      moving.push(a)
      return a
    },
    hide(el: HTMLElement | null) {
      if (!el) return
      el.style.visibility = 'hidden'
      hidden.push(el)
    },
    /** ends it once every animation and `also` are done */
    end(also: Promise<unknown> = Promise.resolve()) {
      void Promise.all([also, ...moving.map((a) => a.finished)]).then(m.stop, () => {})
    },
    get over() {
      return over
    },
    stop() {
      if (over) return
      over = true
      if (running === m) running = null
      for (const a of moving) a.cancel()
      for (const el of hidden) el.style.visibility = ''
      for (const el of added) el.remove()
    },
  }
  endMotion()
  running = m
  // over everything, so a press meant for what was there does nothing here
  const shield = m.add(document.createElement('div'))
  shield.className = 'leaving__shield'
  shield.setAttribute('aria-hidden', 'true')
  document.body.append(shield)
  return m
}

/** Runs `then` with the element `find` gives, in the frame it is there: the same frame, before it is
 * drawn, in the wallet. It waits only while there is no screen at all (`empty`), else ends `m`. */
function once(m: ReturnType<typeof motion>, find: () => HTMLElement | null, then: (el: HTMLElement) => void) {
  const look = (left: number) => () => {
    if (m.over) return
    const el = find()
    if (el) return then(el)
    if (left === 0 || q(document, 'main.screen:not(.leaving *)')) return m.stop()
    requestAnimationFrame(look(left - 1))
  }
  requestAnimationFrame(look(30))
}

/** Each character of the text in `at`, where it stands in the window, spaces left out. */
function charactersIn(at: Element, skip?: string): PaidFrom[] {
  const out: PaidFrom[] = []
  const walk = document.createTreeWalker(at, NodeFilter.SHOW_TEXT)
  const range = document.createRange()
  for (let n = walk.nextNode(); n; n = walk.nextNode()) {
    const from = n.parentElement!
    if (skip && from.closest(skip)) continue
    const style = getComputedStyle(from)
    const color = rgbOf(style.color)
    const text = n.textContent!
    for (let i = 0; i < text.length; i++) {
      if (!text[i].trim()) continue
      range.setStart(n, i)
      range.setEnd(n, i + 1)
      const b = range.getBoundingClientRect()
      out.push({ ch: text[i], x: b.left + b.width / 2, y: b.top + b.height / 2, size: parseFloat(style.fontSize), color })
    }
  }
  return out
}

/** The 64 characters of `hash` in even rows in the middle of `box`, coming on there first. */
function rowsIn(box: Box, hash: string, color: number[]): PaidFrom[] {
  const chars = [...charsOf(hash)]
  const size = 11
  const wide = size * 0.62
  const cols = Math.min(32, Math.floor((box.width * 0.88) / wide))
  const rows = Math.ceil(chars.length / cols)
  return chars.map((ch, i) => {
    const row = Math.floor(i / cols)
    const inRow = Math.min(cols, chars.length - row * cols)
    return { ch, size, color, fresh: true, x: box.left + box.width / 2 + ((i % cols) - (inRow - 1) / 2) * wide, y: box.top + box.height / 2 + (row - (rows - 1) / 2) * size * 1.3 }
  })
}

/** The characters fly from `from` into the picture on `canvas`; resolves once they are in it. */
function fly(m: ReturnType<typeof motion>, canvas: HTMLCanvasElement | null, from: PaidFrom[]): Promise<void> {
  const picture = canvas && pictureOf(canvas)
  if (!picture) return Promise.resolve()
  const over = m.add(document.createElement('canvas'))
  over.className = 'leaving__flight'
  over.setAttribute('aria-hidden', 'true')
  document.body.append(over)
  return new Promise((done) => picture.fly(from, over, done))
}

/** Send's review `el`, still on the page, as its hold starts the payment: it gives way to the
 * payment's screen, in the way the play page asks for. */
export function reviewLeaves(el: HTMLElement) {
  const way = PAY_TRIES.payIn
  if (!way || reducedMotion()) return
  const m = motion()
  const page = document.documentElement
  const was = m.add(pictureOfScreen(el, { left: 0, top: 0, width: page.clientWidth, height: innerHeight }, scrollY, 'under'))
  once(m, () => q(document, '.send-result'), (result) => {
    const screen = result.closest('.screen')!
    const all = [...result.children] as HTMLElement[]
    const foot = q(screen, '.screen-foot')
    const title = q(screen, '.screen-head')
    const poster = q(result, '.poster')!
    m.move(was, { opacity: [1, 0] }, way === 'rise' ? '--duration' : '--duration-light')
    for (const e of [foot, title]) if (e) m.move(e, { opacity: [0, 1] }, '--duration-light')
    if (way === 'rise') {
      const after = { delay: msOf('--duration') }
      for (const e of all) {
        m.move(e, { opacity: [0, 1] }, '--duration-light', after)
        m.move(e, { transform: [`translateY(${token('--space-5')})`, 'none'] }, '--duration-stack', after)
      }
      return m.end()
    }
    // once the review's own words are gone, so two screens' words never stand together
    const later = { delay: msOf('--duration-light') }
    if (way === 'characters') {
      const address = q(was, '.review-summary .addr-blocks')
      const from = address ? charactersIn(address, '.addr-blocks__prefix') : []
      m.hide(address)
      // the picture's own place is empty until they are in it
      for (const e of all) if (!e.matches('.send-result__stage')) m.move(e, { opacity: [0, 1] }, '--duration-light', later)
      return m.end(fly(m, q<HTMLCanvasElement>(result, '.send-result__stage canvas'), from))
    }
    for (const e of all) if (e !== poster) m.move(e, { opacity: [0, 1] }, '--duration-light', later)
    /** `to` comes from where `from` was, at its size, which leaves the review's picture */
    const glide = (from: HTMLElement | null, to: HTMLElement | null, words: boolean) => {
      if (!to) return
      if (!from) return void m.move(to, { opacity: [0, 1] }, '--duration-light', later)
      const [a, b, own] = [words ? wordsBox(from) : from.getBoundingClientRect(), words ? wordsBox(to) : to.getBoundingClientRect(), to.getBoundingClientRect()]
      const k = words ? parseFloat(getComputedStyle(from).fontSize) / parseFloat(getComputedStyle(to).fontSize) : a.width / b.width
      m.hide(from)
      m.move(to, { transform: [`translate(${a.left - own.left - (b.left - own.left) * k}px, ${a.top - own.top - (b.top - own.top) * k}px) scale(${k})`, 'none'], transformOrigin: ['0 0', '0 0'] }, '--duration-stack')
    }
    glide(q(was, '.review-summary .poster__figure'), q(poster, '.poster__figure'), true)
    const to = q(poster, '.send-result__to')!
    // its word "to" comes on in place; the picture and the name come from the review's
    m.move(to, { color: ['transparent', getComputedStyle(to).color] }, '--duration-light', later)
    glide(q(was, '.review-summary .addr-pic'), q(to, '.addr-pic'), false)
    glide(q(was, '.review-summary .addr-full__name'), q(to, ':scope > :last-child'), true)
    m.end()
  })
}

/** A site's review's sheet `el`, still on the page, as its transaction, signed and saved, goes out:
 * it gives way to the strip that says so, in the way the play page asks for. `hash`: the Safe
 * transaction's. */
export function sheetLeaves(el: HTMLElement, hash: string | undefined) {
  const way = PAY_TRIES.sheet
  if (!way || reducedMotion()) return
  const m = motion()
  const box = el.getBoundingClientRect()
  const hold = q(el, '[data-testid="flat-site-approve"]')
  const button = hold?.getBoundingClientRect()
  const ink = hold && rgbOf(getComputedStyle(hold).color)
  const was = m.add(pictureOfScreen(el, box, 0, 'over'))
  const copy = was.firstElementChild as HTMLElement
  copy.scrollTop = el.scrollTop
  once(m, () => q(document, '.submit-strip__row'), (row) => {
    const strip = row.closest<HTMLElement>('.submit-strip')!
    if (way === 'fold') {
      const top = Math.max(0, strip.getBoundingClientRect().top - box.top)
      const bottom = Math.max(0, box.height - top - row.getBoundingClientRect().height)
      const edge = m.add(document.createElement('div'))
      edge.className = 'leaving__edge'
      document.body.append(edge)
      m.move(copy, { opacity: [1, 0] }, '--duration-light')
      m.move(copy, { transform: ['none', `translateY(calc(-1 * ${token('--space-7')}))`] }, '--duration-stack')
      m.move(was, { clipPath: ['inset(0 0 0 0)', `inset(${top}px 0 ${bottom}px 0)`] }, '--duration-stack')
      // by its place, not a transform, so it keeps to the clip's edge in every frame
      m.move(edge, { top: [`${box.bottom}px`, `${box.bottom - bottom}px`] }, '--duration-stack')
      // what it folded into shows once it is as small as the strip
      for (const e of [was, edge]) m.move(e, { opacity: [1, 0] }, '--duration', { delay: msOf('--duration-stack') - msOf('--duration'), composite: 'replace' })
      return m.end()
    }
    /** what the sheet says goes first, then its ground, so two screens' words never stand together */
    const fade = (delay: number) => {
      m.move(copy, { opacity: [1, 0] }, '--duration-light', { delay })
      m.move(was, { opacity: [1, 0] }, '--duration-light', { delay: delay + msOf('--duration') })
    }
    if (way === 'rise' || !button || !hash) {
      m.move(copy, { transform: ['none', `translateY(calc(-1 * ${token('--space-5')}))`] }, '--duration-stack')
      fade(0)
      return m.end()
    }
    const label = q(copy, '.screen-foot .btn--primary, .screen-foot .btn--danger')
    if (label) m.move(label, { color: [getComputedStyle(label).color, 'transparent'] }, '--duration')
    fade(msOf('--duration'))
    m.end(fly(m, q<HTMLCanvasElement>(row, 'canvas'), rowsIn(button, hash, ink!)))
  })
}
