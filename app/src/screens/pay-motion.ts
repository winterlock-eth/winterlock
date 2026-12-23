// How one screen of a payment gives way to the next: Send's review to the payment's screen, and a site's review to the submitting strip.
// Decoration only, never waited for: the screen that follows is there, whole and up to date, from
// the first frame. What was there before stays as a picture of itself, a copy no one can press, tab
// to or hear, that fades, folds or lets its characters go; until it is gone a clear layer takes the
// presses, so a second press does nothing. The motion ends at once, with the screen as it is, where
// what it leads to goes away first (a payment that failed before it was saved). With reduced motion
// there is none. Times and curves are the design system's tokens (design/components.css, 53 and 60).

import type { PaidFrom } from '../../../design/visuals/paid.js'
import { rgbOf } from '../../../design/visuals/paid.js'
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

/** Send's review `el`, still on the page, as its hold starts the payment: it fades, and the characters
 * of the address paid fly into the picture of the payment's screen (Max, Q406). */
export function reviewLeaves(el: HTMLElement) {
  if (reducedMotion()) return
  const m = motion()
  const page = document.documentElement
  const was = m.add(pictureOfScreen(el, { left: 0, top: 0, width: page.clientWidth, height: innerHeight }, scrollY, 'under'))
  once(m, () => q(document, '.send-result'), (result) => {
    const screen = result.closest('.screen')!
    m.move(was, { opacity: [1, 0] }, '--duration-light')
    for (const e of [q(screen, '.screen-foot'), q(screen, '.screen-head')]) if (e) m.move(e, { opacity: [0, 1] }, '--duration-light')
    const address = q(was, '.review-summary .addr-blocks')
    const from = address ? charactersIn(address, '.addr-blocks__prefix') : []
    m.hide(address)
    // once the review's own words are gone, so two screens' words never stand together; the picture's
    // own place is empty until the characters are in it
    for (const e of [...result.children]) if (!e.matches('.send-result__stage')) m.move(e, { opacity: [0, 1] }, '--duration-light', { delay: msOf('--duration-light') })
    m.end(fly(m, q<HTMLCanvasElement>(result, '.send-result__stage canvas'), from))
  })
}

/** A site's review's sheet `el`, still on the page, as its transaction, signed and saved, goes out: it
 * folds up into the strip that says so (Max, Q409, Q419). */
export function sheetLeaves(el: HTMLElement) {
  if (reducedMotion()) return
  const m = motion()
  const box = el.getBoundingClientRect()
  const was = m.add(pictureOfScreen(el, box, 0, 'over'))
  const copy = was.firstElementChild as HTMLElement
  copy.scrollTop = el.scrollTop
  once(m, () => q(document, '.submit-strip__row'), (row) => {
    const strip = row.closest<HTMLElement>('.submit-strip')!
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
    m.end()
  })
}
