// The play page's open decisions (main.tsx), their pure parts: the decisions file as read, the key a
// decision's note is under, the order its views step in, and what the page's link asks for.
//
// The file (app/play-decisions.json, served at /__play-decisions) is a list of decisions:
//   [{ "id": "Q3", "title": "…", "question": "…", "recommendation": "…",
//      "views": [{ "state": "safe-check", "width": 320, "note": "…" }] }]
// id is required (letters, digits, ".", "_" or "-"); title, question and recommendation are text;
// a view's state is a play state's id, its width (optional) the frame's width in px, its note optional.

/** The frame's widths a link or a view may set, in px; the narrowest is the panel's least. */
export const MIN_WIDTH = 280
export const MAX_WIDTH = 1200

export type View = { state: string; width?: number; note?: string }
export type Decision = { id: string; title: string; question: string; recommendation: string; views: View[] }
/** The decisions read, and what in the file couldn't be read, one line each. */
export type Decisions = { list: Decision[]; problems: string[] }

const FILE = 'app/play-decisions.json'

/** A width in px from a link or the file: a whole number from MIN_WIDTH to MAX_WIDTH, else null. */
export function widthOf(w: unknown): number | null {
  const n = typeof w === 'string' && /^\d+$/.test(w) ? Number(w) : w
  return typeof n === 'number' && Number.isInteger(n) && n >= MIN_WIDTH && n <= MAX_WIDTH ? n : null
}

const isObject = (x: unknown): x is Record<string, unknown> => typeof x === 'object' && x !== null && !Array.isArray(x)

/** The decisions file's text (null: there is no file) as decisions. An entry or a view that can't
 * be read is left out and named in `problems`; a field of the wrong type reads as empty. */
export function parseDecisions(text: string | null, states: readonly string[]): Decisions {
  if (text === null) return { list: [], problems: [] }
  let data: unknown
  try {
    data = JSON.parse(text)
  } catch (e) {
    return { list: [], problems: [`${FILE} isn’t JSON: ${e instanceof Error ? e.message : String(e)}`] }
  }
  if (!Array.isArray(data)) return { list: [], problems: [`${FILE} isn’t a list of decisions`] }
  const list: Decision[] = []
  const problems: string[] = []
  data.forEach((d, i) => {
    if (!isObject(d) || typeof d.id !== 'string' || !/^[\w.-]+$/.test(d.id)) return problems.push(`Entry ${i + 1}: no id (letters, digits, “.”, “_” or “-”)`)
    const id = d.id
    if (list.some((o) => o.id === id)) return problems.push(`${id}: a second decision with this id, left out`)
    const text = (field: string) => {
      const v = d[field]
      if (v === undefined || typeof v === 'string') return v ?? ''
      problems.push(`${id}: its ${field} isn’t text`)
      return ''
    }
    const views: View[] = []
    if (d.views !== undefined && !Array.isArray(d.views)) problems.push(`${id}: its views aren’t a list`)
    ;(Array.isArray(d.views) ? d.views : []).forEach((v, j) => {
      const at = `${id}, view ${j + 1}`
      if (!isObject(v) || typeof v.state !== 'string' || !states.includes(v.state)) return problems.push(`${at}: no play state “${isObject(v) ? String(v.state) : ''}”`)
      const view: View = { state: v.state }
      if (v.width !== undefined) {
        const w = widthOf(v.width)
        if (w === null) problems.push(`${at}: width ${JSON.stringify(v.width)} isn’t from ${MIN_WIDTH} to ${MAX_WIDTH} px, the frame keeps its width`)
        else view.width = w
      }
      if (typeof v.note === 'string' && v.note.trim()) view.note = v.note.trim()
      views.push(view)
    })
    list.push({ id, title: text('title'), question: text('question'), recommendation: text('recommendation'), views })
  })
  return { list, problems }
}

export const DECISION = 'decision:'
/** The key a decision's note is under in the notes (notes.ts), apart from every state's and screen's. */
export const decisionKey = (id: string) => `${DECISION}${id}`

/** A view as its button reads: "safe-check · 320 px — the rows under the picture". */
export const viewLabel = (v: View) => [v.state, v.width ? ` · ${v.width} px` : '', v.note ? ` — ${v.note}` : ''].join('')

/** A view of a decision: the decision's id and the view's place in its views. */
export type Spot = { id: string; view: number }

/** Every view of every decision, in the file's order. */
export const spots = (list: Decision[]): Spot[] => list.flatMap((d) => d.views.map((_, view) => ({ id: d.id, view })))

/** The view before (-1) or after (1) `at` among all the decisions' views, or null at either end. From
 * a decision without views (view -1), the nearest view of a decision before or after it. */
export function step(list: Decision[], at: Spot, by: 1 | -1): Spot | null {
  const all = spots(list)
  const i = all.findIndex((s) => s.id === at.id && s.view === at.view)
  if (i >= 0) return all[i + by] ?? null
  const d = list.findIndex((x) => x.id === at.id)
  const order = (s: Spot) => list.findIndex((x) => x.id === s.id)
  return (by > 0 ? all.find((s) => order(s) > d) : [...all].reverse().find((s) => order(s) < d)) ?? null
}

/** What the page's link asks for: `#<state>`, with `&w=<px>` after it or `?w=<px>` for the frame's
 * width, and `?decision=<id>` for the decisions on that decision's first view. */
export type Link = { state: string | null; decision: string | null; width: number | null }

export function parseLink(search: string, hash: string): Link {
  const q = new URLSearchParams(search)
  const parts = hash.replace(/^#/, '').split('&')
  const h = new URLSearchParams(parts.filter((p) => p.includes('=')).join('&'))
  return {
    state: parts.find((p) => p && !p.includes('=')) ?? null,
    decision: q.get('decision') || null,
    width: widthOf(h.get('w') ?? q.get('w')),
  }
}
