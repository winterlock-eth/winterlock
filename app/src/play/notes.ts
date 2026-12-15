// The play page's notes, their pure parts (main.tsx): where in the list the frame is as the panel
// goes from screen to screen, the key a note is kept under, and the notes as saved and as Markdown.

import { DECISION } from './decisions'
import { SCREENS, STATES } from './states'

/** A note typed beside the frame, with the frame's route when it was last typed; a decision's note
 * also keeps the decision's title as it was then. */
export type Note = { text: string; screen: string; title?: string }
/** The notes: each under a state's id, under screenKey(route) for a screen noted apart from a
 * state (one of SCREENS, or a route the frame went to that the list doesn't have), or under
 * decisionKey(id) for an open decision (decisions.ts). */
export type Notes = Record<string, Note>

/** Where the list and the notes are: a state, or a screen the frame went to from it. */
export type Where = { state: string; screen: string | null }

const same = (a: string, b: string) => a.toLowerCase() === b.toLowerCase()

/** The SCREENS entry for a route, if there is one. */
export const screenOf = (route: string) => SCREENS.find(([, r]) => same(r, route))

/** Where the list goes when the frame goes to `route`. A screen picked from the list stays on it;
 * then (a) the current state stays if this is its route (many states open at /); (b) the one state
 * with this route; (c) the SCREENS entry with it; (d) the current state kept, the notes on the
 * route. */
export function follow(at: Where, route: string): Where {
  if (at.screen !== null && same(at.screen, route)) return at
  const current = STATES.find((s) => s.id === at.state)
  if (current && same(current.route, route)) return { state: at.state, screen: null }
  const states = STATES.filter((s) => same(s.route, route))
  if (states.length === 1) return { state: states[0].id, screen: null }
  return { state: at.state, screen: screenOf(route)?.[1] ?? route }
}

export const screenKey = (route: string) => `screen:${route}`

/** The key the notes for `at` are under. */
export const noteKey = (at: Where) => (at.screen === null ? at.state : screenKey(at.screen))

/** What the notes for `at` are on: the state's label, the screen's, or else the route. */
export function noteLabel(at: Where): string {
  if (at.screen === null) return STATES.find((s) => s.id === at.state)?.label ?? at.state
  return screenOf(at.screen)?.[0] ?? at.screen
}

/** Notes as they were saved: those of the play page's earlier looks under "state|look", the rich
 * and the lean look's read as the state's (a state's own first, then rich's, then lean's). */
export function byState(saved: Notes): Notes {
  const rank = (look: string | undefined) => ['', 'rich', 'lean'].indexOf(look ?? '')
  const out: Notes = {}
  const at: Record<string, number> = {}
  for (const [key, n] of Object.entries(saved)) {
    const [state, look] = key.split('|')
    const r = rank(look)
    if (r < 0 || (state in at && at[state] <= r)) continue
    out[state] = n
    at[state] = r
  }
  return out
}

/** The notes as Markdown: the states' in the list's order, the screens' by route, the decisions' by
 * id, then any other key's (a state no longer in the list), so that no note is left out. */
export function notesMd(notes: Notes): string {
  const out = [`# Play notes`, ``, `Saved ${new Date().toISOString().slice(0, 16).replace('T', ' ')} UTC. One section per state, then the screens noted apart from a state, then the open decisions; "screen" is the frame's route when the note was last typed.`]
  const typed = Object.keys(notes).filter((k) => notes[k].text.trim())
  for (const s of STATES) {
    const n = notes[s.id]
    if (n?.text.trim()) out.push(``, `## ${s.label} (\`${s.id}\`), screen: \`${n.screen}\``, ``, n.text.trim())
  }
  const routes = typed
    .filter((k) => k.startsWith(screenKey('')))
    .map((k) => k.slice(screenKey('').length))
    .sort()
  if (routes.length) out.push(``, `## Screens`)
  for (const route of routes) {
    const label = screenOf(route)?.[0]
    out.push(``, label ? `### ${label}: \`${route}\`` : `### \`${route}\``, ``, notes[screenKey(route)].text.trim())
  }
  const decisions = typed.filter((k) => k.startsWith(DECISION)).sort((a, b) => a.localeCompare(b, 'en', { numeric: true }))
  for (const k of decisions) {
    const title = notes[k].title?.replace(/\s+/g, ' ').trim()
    out.push(``, `## Decision ${k.slice(DECISION.length)}${title ? `: ${title}` : ''}`, ``, notes[k].text.trim())
  }
  const other = typed.filter((k) => !k.startsWith(screenKey('')) && !k.startsWith(DECISION) && !STATES.some((s) => s.id === k)).sort()
  if (other.length) out.push(``, `## Other notes`)
  for (const k of other) out.push(``, `### \`${k}\`, screen: \`${notes[k].screen}\``, ``, notes[k].text.trim())
  return out.join('\n') + '\n'
}
