// The play page (npm run play, vite.play.config.ts): the app at the side panel's size in a frame,
// and a bar to pick a named state (states.ts) or jump to a screen, or to step through the open
// decisions' views (decisions.ts). The frame is this page again with ?state=: it empties this
// origin's storage, seeds the state, and opens the real app as the extension's side panel, on
// stand-ins for the chain, the relayer and Safe's service. Under the bar's build line, the count on
// the toolbar icon, as the frame's background script draws it (chrome.ts).

import { type ComponentChildren, render } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { openDb } from '../lib/db'
import { trackInput } from '../lib/input-mode'
import { type PlayBuild, TOOLBAR, installPanel } from './chrome'
import { type Decisions, type Link, type Spot, MIN_WIDTH, decisionKey, parseDecisions, parseLink, spots, step, viewLabel } from './decisions'
import { readPasskey } from '../lib/passkey'
import { hidePasskey } from './passkey'
import { type Notes, type Where, byState, follow, noteKey, noteLabel, notesMd, screenKey, screenOf } from './notes'
import { SCREENS, STATES } from './states'
import { network, standIns } from './world'
// the design system's helpers, as the app's entry loads them (src/main.tsx): the terms' tips
import '../../../design/visuals/kit.js'
// the turning # mark (V-42), which the welcome shows
import '../../../design/visuals/turn.js'
// the intro pictures (V-43), before the password
import '../../../design/visuals/intro.js'

/** One line to the play server's log (app/play-log.jsonl): what this browser did with a state. */
function report(id: string, step: string, more: object = {}) {
  const line = JSON.stringify({ at: new Date().toISOString(), state: id, step, ...more })
  fetch('/__play-log', { method: 'POST', body: line, keepalive: true }).catch(() => undefined)
}

async function frame(id: string, ns: string | null) {
  // With ?ns=, this frame's databases get names of their own ("winterlock@<ns>"), so frames of
  // several states can run side by side in one page without emptying each other's.
  const tag = ns ? `@${ns}` : ''
  if (ns) {
    const open = indexedDB.open.bind(indexedDB)
    indexedDB.open = (name: string, version?: number) => open(name + tag, version)
  }
  const state = STATES.find((s) => s.id === id) ?? STATES[0]
  const g = globalThis as any
  addEventListener('error', (e) => report(id, 'error', { message: e.message, source: `${e.filename}:${e.lineno}` }))
  addEventListener('unhandledrejection', (e) => report(id, 'rejection', { message: String(e.reason?.message ?? e.reason) }))
  report(id, 'start', {
    agent: navigator.userAgent,
    host: location.host,
    secure: g.isSecureContext,
    browserGlobal: typeof g.browser,
    browserRuntime: !!g.browser?.runtime,
    chromeGlobal: typeof g.chrome,
    databases: (await indexedDB.databases?.())?.map((d) => d.name),
  })
  installPanel(BUILD)
  const w = standIns()
  network(w)
  // this frame's databases go (with ?ns=, the names that end in it; without, every name without
  // one): the state starts from an empty browser
  const blocked: string[] = []
  for (const d of await indexedDB.databases())
    if (d.name && (ns ? d.name.endsWith(tag) : !d.name.includes('@')))
      await new Promise((done) => {
        const r = indexedDB.deleteDatabase(d.name!)
        r.onsuccess = r.onerror = done
        r.onblocked = () => (blocked.push(d.name!), done(undefined))
      })
  const db = await openDb()
  hidePasskey()
  await state.seed?.(db, w)
  await readPasskey()
  const kept = Object.keys(await g.chrome.storage.session.get(null))
  report(id, 'seeded', { blocked, session: kept, standIn: g.browser === g.chrome })
  history.replaceState(null, '', `#${state.route}`)
  await import('../styles.css')
  // the extension's ground (index.html's body): the grained night
  document.body.classList.add('stratum--night', 'stratum--grain')
  const { Catalog } = await import('./catalog')
  render(<Catalog db={db} />, root)
  state.then?.(w).catch((e) => console.error('play:', e))
  setTimeout(() => {
    const h = document.querySelector('h1, h2')?.textContent?.trim()
    report(id, 'shown', { route: location.hash, heading: h, locked: !!document.querySelector('[data-testid="vault-unlock"]') })
  }, 3000)
}

/** The app's version and the branch and commit the play server started on (vite.play.config.ts);
 * none from a server started before it told them. */
declare const __PLAY_BUILD__: PlayBuild
const BUILD = typeof __PLAY_BUILD__ === 'undefined' ? null : __PLAY_BUILD__

// The page stays in the window, and the list scrolls in its column; narrower than the three
// columns, the notes go under the list.
const CSS = `
html, body { height: 100%; }
body { margin: 0; overflow: hidden; font: 14px/1.4 system-ui, sans-serif; background: #d9dcdb; color: #1b1d1f; }
.play { box-sizing: border-box; height: 100vh; display: grid; grid-template: "nav panel notes" minmax(0, 1fr) / 260px auto 300px; gap: 16px 24px; padding: 16px; align-items: start; }
.play nav { grid-area: nav; align-self: stretch; display: flex; flex-direction: column; min-height: 0; }
.play nav .list { flex: 1; min-height: 0; overflow-y: auto; padding-right: 6px; }
.play h1 { font-size: 15px; margin: 0 0 4px; }
.play .build { margin: 0 0 8px; }
.play h2 { font-size: 12px; text-transform: uppercase; letter-spacing: .04em; color: #555; margin: 16px 0 6px; }
.play button { display: block; width: 100%; text-align: left; margin: 2px 0; padding: 5px 8px; font: inherit; border: 1px solid transparent; border-radius: 4px; background: none; cursor: pointer; }
.play button:hover { background: #c9cccb; }
.play button.on { background: #fff; border-color: #999; }
.play .panel { grid-area: panel; resize: both; overflow: hidden; width: 360px; height: 690px; max-height: calc(100% - 2px); min-width: ${MIN_WIDTH}px; min-height: 300px; border: 1px solid #888; background: #fff; }
.play iframe { width: 100%; height: 100%; border: 0; display: block; }
.play p { color: #555; font-size: 12px; }
.play .notes { grid-area: notes; max-height: 100%; overflow-y: auto; }
.play .notes .for { color: #1b1d1f; margin: 0 0 6px; overflow-wrap: anywhere; }
.play .notes textarea { box-sizing: border-box; width: 100%; height: 320px; font: inherit; padding: 8px; border: 1px solid #888; border-radius: 4px; resize: vertical; }
.play .notes button { width: auto; margin-top: 8px; border-color: #888; background: #fff; }
.play .has-note::after { content: " •"; color: #b36f05; }
.play .modes { display: flex; gap: 4px; margin: 0 0 8px; }
.play .modes button { flex: auto; width: auto; margin: 0; text-align: center; border-color: #999; }
.play .modes button.on { border-color: #1b1d1f; font-weight: 600; }
.play .problem { color: #1b1d1f; border-left: 3px solid #b36f05; padding-left: 6px; overflow-wrap: anywhere; }
.play .notes .text { color: #1b1d1f; font-size: 14px; white-space: pre-wrap; margin: 0 0 8px; }
.play .notes .views button { width: 100%; margin: 4px 0 0; }
.play .notes .views button.on { background: #1b1d1f; border-color: #1b1d1f; color: #fff; }
.play .notes .steps { display: flex; gap: 8px; align-items: center; }
.play .notes .steps button { margin: 0; }
.play .notes .steps span { flex: 1; text-align: center; color: #555; font-size: 12px; }
.play .notes .decision + h2 { margin-top: 20px; }
.play .notes .decision ~ textarea { height: 200px; }
@media (max-width: 1040px) {
  .play { grid-template: "nav panel" minmax(0, 1fr) "notes panel" auto / minmax(0, 1fr) auto; }
  .play .notes { max-height: 55vh; }
  .play .notes textarea, .play .notes .decision ~ textarea { height: 140px; }
}
`

/** The frame's route, as the app reads its own (app.tsx). */
const frameRoute = (w: Window) => decodeURIComponent(w.location.hash.replace(/^#/, '')) || '/'

/** What the notes box writes to: the key in the notes (notes.ts), what it names, and a decision's
 * title, kept with its note. */
type NoteOn = { key: string; label: ComponentChildren; title?: string }

/** Notes typed beside the frame, one for each state, screen or decision (notes.ts), with the screen
 * they were typed on; the play server keeps them (vite.play.config.ts, /__play-notes), as the frame
 * empties this origin's storage. With nothing to write to (`on` null), the hint alone. */
function NotesPad(props: { on: NoteOn | null; hint: string; frame: { current: HTMLIFrameElement | null }; onNotes: (n: Notes) => void; children?: ComponentChildren }) {
  const [notes, setNotes] = useState<Notes | null>(null)
  const [status, setStatus] = useState('')
  // the saved notes couldn't be read: no box, as a save from an empty one would write over them all
  const [unread, setUnread] = useState(false)
  const timer = useRef<ReturnType<typeof setTimeout>>()
  useEffect(() => {
    fetch('/__play-notes')
      .then((r) => {
        if (!r.ok) throw new Error(`HTTP ${r.status}`)
        return r.json()
      })
      .then((saved: Notes) => { const n = byState(saved); setNotes(n); props.onNotes(n) })
      .catch(() => setUnread(true))
  }, [])
  async function save(n: Notes) {
    const r = await fetch('/__play-notes', { method: 'POST', body: JSON.stringify({ notes: n, md: notesMd(n) }) })
    setStatus(r.ok ? `Sent ${new Date().toTimeString().slice(0, 5)}: ${Object.keys(n).length} notes in app/play-notes.md` : 'Not saved: is the play server running?')
  }
  const on = props.on
  function type(text: string) {
    if (!on) return
    const next = { ...notes }
    if (text.trim()) next[on.key] = { text, screen: props.frame.current?.contentWindow?.location.hash.slice(1) || '/', ...(on.title !== undefined && { title: on.title }) }
    else delete next[on.key]
    setNotes(next)
    props.onNotes(next)
    setStatus('Typing…')
    clearTimeout(timer.current)
    timer.current = setTimeout(() => save(next).catch(() => setStatus('Not saved: is the play server running?')), 800)
  }
  if (unread)
    return (
      <div class="notes">
        {props.children}
        <p>The saved notes couldn’t be read, so writing is off here: a save now would write over them. Check that the play server runs, then reload the page.</p>
      </div>
    )
  if (!notes) return null
  return (
    <div class="notes">
      {props.children}
      <h2>Notes</h2>
      {on ? (
        <>
          <p class="for">Notes on: {on.label}</p>
          <textarea value={notes[on.key]?.text ?? ''} onInput={(e) => type((e.target as HTMLTextAreaElement).value)} placeholder="What to change here" />
          <button type="button" onClick={() => save(notes).catch(() => setStatus('Not saved: is the play server running?'))}>Send notes</button>
          <p>{status || props.hint}</p>
        </>
      ) : (
        <p>{props.hint}</p>
      )}
    </div>
  )
}

/** The open decisions from the play server (vite.play.config.ts, /__play-decisions): none where it
 * has no file; a server started before it served them answers with a page, not JSON. */
async function fetchDecisions(): Promise<Decisions> {
  const ids = STATES.map((s) => s.id)
  try {
    const r = await fetch('/__play-decisions', { cache: 'no-store' })
    if (r.status === 404) return parseDecisions(null, ids)
    if (!r.ok || !r.headers.get('content-type')?.includes('json')) return { list: [], problems: ['The play server doesn’t serve the decisions yet: restart it.'] }
    return parseDecisions(await r.text(), ids)
  } catch {
    return { list: [], problems: ['The decisions couldn’t be read: is the play server running?'] }
  }
}

/** The bar and the frame. The picked state is in this page's #, a decision in ?decision=, so a
 * reload keeps them (decisions.ts, parseLink); the link's width, or a view's, sets the frame's. */
function Bar(props: { decisions: Decisions; link: Link }) {
  const [decisions, setDecisions] = useState(props.decisions)
  // the decision the link asks for opens on its first view
  const asked = props.link.decision === null ? undefined : props.decisions.list.find((d) => d.id === props.link.decision)
  const [mode, setMode] = useState<'states' | 'decisions'>(props.link.decision === null ? 'states' : 'decisions')
  const [chosen, setChosen] = useState<Spot | null>(props.link.decision === null ? null : { id: props.link.decision, view: asked?.views.length ? 0 : -1 })
  // the state the frame is seeded with; each pick starts the frame afresh, the same state again included
  const [seed, setSeed] = useState(() => ({ id: asked?.views[0]?.state ?? props.link.state ?? STATES[0].id, n: 0 }))
  // where the list and the notes are: the picked state, then the screens the frame goes to
  const [at, setAt] = useState<Where>(() => ({ state: seed.id, screen: null }))
  const frameRef = useRef<HTMLIFrameElement>(null)
  const panelRef = useRef<HTMLDivElement>(null)
  const listRef = useRef<HTMLDivElement>(null)
  const [noted, setNoted] = useState<Notes>({})
  // the toolbar icon as the frame's background script last drew it (chrome.ts, TOOLBAR): its count
  // and its title; null until it draws
  const [icon, setIcon] = useState<{ text: string; title: string } | null>(null)
  useEffect(() => listRef.current?.querySelector('.on')?.scrollIntoView({ block: 'nearest' }), [at, mode, chosen])
  useEffect(() => {
    const drawn = (e: MessageEvent) => {
      if (e.origin === location.origin && e.source === frameRef.current?.contentWindow && e.data?.type === TOOLBAR) setIcon({ text: String(e.data.text ?? ''), title: String(e.data.title ?? '') })
    }
    addEventListener('message', drawn)
    return () => removeEventListener('message', drawn)
  }, [])
  useEffect(() => size(asked?.views[0]?.width ?? props.link.width), [])
  /** Sets the frame's width; dragging the panel's corner sets it too. */
  function size(width: number | null | undefined) {
    if (width && panelRef.current) panelRef.current.style.width = `${width}px`
  }
  function load(id: string) {
    setSeed((s) => ({ id, n: s.n + 1 }))
    setIcon(null)
    setAt({ state: id, screen: null })
  }
  function pick(id: string) {
    history.replaceState(null, '', `${location.pathname}#${id}`)
    load(id)
  }
  /** A decision's view: its state afresh, at its width. */
  function show(spot: Spot) {
    setChosen(spot)
    history.replaceState(null, '', `${location.pathname}?decision=${encodeURIComponent(spot.id)}`)
    const view = decisions.list.find((d) => d.id === spot.id)?.views[spot.view]
    if (!view) return
    size(view.width)
    load(view.state)
  }
  function toMode(m: 'states' | 'decisions') {
    setMode(m)
    if (m === 'states') return history.replaceState(null, '', `${location.pathname}#${at.state}`)
    if (chosen) history.replaceState(null, '', `${location.pathname}?decision=${encodeURIComponent(chosen.id)}`)
    // the file may have changed since the page loaded
    fetchDecisions().then(setDecisions)
  }
  function jump(route: string) {
    setAt((a) => ({ state: a.state, screen: route }))
    frameRef.current!.contentWindow!.location.hash = route
  }
  // The list follows the frame's route once the panel is used (a click or a key in it): the steps a
  // state opens with (a site's request, a click) leave it on the state. The frame isn't reloaded.
  function watch(f: HTMLIFrameElement) {
    const w = f.contentWindow
    if (!w) return
    let used = false
    const use = (e: Event) => (used ||= e.isTrusted)
    w.addEventListener('pointerdown', use, true)
    w.addEventListener('keydown', use, true)
    w.addEventListener('hashchange', () => used && setAt((a) => follow(a, frameRoute(w))))
  }
  // the screen entry the list is on, if the frame's route is one of SCREENS
  const listed = at.screen === null ? undefined : screenOf(at.screen)?.[1]
  // what the notes box writes to: the state or the screen the list is on, or the chosen decision
  const decision = mode === 'decisions' && chosen ? decisions.list.find((d) => d.id === chosen.id) : undefined
  const on: NoteOn | null =
    mode === 'states'
      ? { key: noteKey(at), label: at.screen === null || listed ? <strong>{noteLabel(at)}</strong> : <code>{noteLabel(at)}</code> }
      : decision
        ? { key: decisionKey(decision.id), label: <strong>Decision {decision.id}</strong>, title: decision.title }
        : null
  const hint =
    mode === 'states'
      ? 'Saved as you type. A dot in the list marks a state or a screen with a note.'
      : decision
        ? 'Saved as you type, under this decision. A dot in the list marks a decision with a note.'
        : chosen
          ? `There’s no open decision ${chosen.id} in app/play-decisions.json.`
          : decisions.list.length
            ? 'Pick a decision, or Next for the first view.'
            : 'No open decisions.'
  return (
    <div class="play">
      <style>{CSS}</style>
      <nav>
        <h1>Winterlock: screens and states</h1>
        <div class="modes" role="group" aria-label="The list">
          <button type="button" class={mode === 'states' ? 'on' : ''} aria-pressed={mode === 'states'} onClick={() => toMode('states')}>
            States
          </button>
          <button type="button" class={mode === 'decisions' ? 'on' : ''} aria-pressed={mode === 'decisions'} onClick={() => toMode('decisions')}>
            Open decisions ({decisions.list.length})
          </button>
        </div>
        <p class="build">
          {BUILD ? (
            <>
              Server started on <code>{BUILD.branch}</code> at <code>{BUILD.commit}</code>.
            </>
          ) : (
            'The server’s branch and commit aren’t known: it started before it showed them.'
          )}{' '}
          No hot reload: reload this page after a change.
        </p>
        {icon && (
          <p class="build">
            The toolbar icon: {icon.text ? <strong>{icon.text}</strong> : 'no count'}
            {icon.title && `, “${icon.title}”`}
          </p>
        )}
        <div class="list" ref={listRef}>
          {mode === 'decisions' ? (
            <>
              <h2>Open decisions</h2>
              {decisions.list.map((d) => (
                <button key={d.id} type="button" class={`${d.id === chosen?.id ? 'on' : ''} ${noted[decisionKey(d.id)] ? 'has-note' : ''}`} onClick={() => show({ id: d.id, view: d.views.length ? 0 : -1 })}>
                  <strong>{d.id}</strong> {d.title}
                </button>
              ))}
              {decisions.list.length === 0 && <p>No open decisions.</p>}
              {decisions.problems.map((p) => (
                <p key={p} class="problem">
                  {p}
                </p>
              ))}
              <p>Questions waiting for a look, from app/play-decisions.json. A decision opens on its first view; Previous and Next step through every view. A note here stays with the decision, apart from the state’s.</p>
            </>
          ) : (
            <>
              <h2>States</h2>
              {STATES.map((s) => (
                <button key={s.id} type="button" class={`${s.id === at.state && !listed ? 'on' : ''} ${noted[s.id] ? 'has-note' : ''}`} onClick={() => pick(s.id)}>
                  {s.label}
                </button>
              ))}
              <h2>Screens</h2>
              {SCREENS.map(([label, route]) => (
                <button key={route} type="button" class={`${route === listed ? 'on' : ''} ${noted[screenKey(route)] ? 'has-note' : ''}`} onClick={() => jump(route)}>
                  {label}
                </button>
              ))}
              <p>A state starts from its sample data each time it is picked. What you do in the panel stays until the next pick; the list and the notes follow the panel from screen to screen. Drag the panel’s corner to resize it.</p>
            </>
          )}
        </div>
      </nav>
      <div class="panel" ref={panelRef}>
        <iframe key={`${seed.id}/${seed.n}`} ref={frameRef} src={`/?state=${encodeURIComponent(seed.id)}`} title="Winterlock side panel" onLoad={(e) => watch(e.currentTarget)} />
      </div>
      {/* one notes box for both modes, so that its notes stay as typed when the mode changes */}
      <NotesPad on={on} hint={hint} frame={frameRef} onNotes={setNoted}>
        {mode === 'decisions' && <DecisionView decisions={decisions} chosen={chosen} show={show} />}
      </NotesPad>
    </div>
  )
}

/** Over the notes in the decisions' mode: Previous and Next over every view, and the chosen
 * decision's question, recommendation and views. */
function DecisionView(props: { decisions: Decisions; chosen: Spot | null; show: (s: Spot) => void }) {
  const { list } = props.decisions
  const { chosen, show } = props
  const all = spots(list)
  const prev = chosen ? step(list, chosen, -1) : null
  const next = chosen ? step(list, chosen, 1) : (all[0] ?? null)
  const at = chosen ? all.findIndex((s) => s.id === chosen.id && s.view === chosen.view) : -1
  const d = chosen ? list.find((x) => x.id === chosen.id) : undefined
  return (
    <>
      {all.length > 0 && (
        <div class="steps">
          <button type="button" disabled={!prev} onClick={() => prev && show(prev)}>
            ← Previous
          </button>
          <span>{at >= 0 ? `View ${at + 1} of ${all.length}` : `${all.length} views`}</span>
          <button type="button" disabled={!next} onClick={() => next && show(next)}>
            Next →
          </button>
        </div>
      )}
      {d && (
        <div class="decision">
          <h2>Decision {d.id}</h2>
          {d.title && (
            <p class="text">
              <strong>{d.title}</strong>
            </p>
          )}
          {d.question && <p class="text">{d.question}</p>}
          {d.recommendation && (
            <>
              <h2>Recommendation</h2>
              <p class="text">{d.recommendation}</p>
            </>
          )}
          <h2>Views</h2>
          {d.views.length ? (
            <div class="views">
              {d.views.map((v, i) => (
                <button key={i} type="button" class={i === chosen?.view ? 'on' : ''} title={STATES.find((s) => s.id === v.state)?.label} onClick={() => show({ id: d.id, view: i })}>
                  {viewLabel(v)}
                </button>
              ))}
            </div>
          ) : (
            <p>No views named for this decision.</p>
          )}
        </div>
      )}
    </>
  )
}

// last: the bar reads CSS above as it renders
const root = document.getElementById('app')!
const query = new URLSearchParams(location.search)
const asked = query.get('state')
trackInput()
if (asked === null) fetchDecisions().then((decisions) => render(<Bar decisions={decisions} link={parseLink(location.search, location.hash)} />, root))
else
  frame(asked, query.get('ns')).catch((e) => {
    console.error(e)
    root.textContent = `play: ${e instanceof Error ? e.message : String(e)}`
  })
