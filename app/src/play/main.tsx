// The play page (npm run play, vite.play.config.ts): the app at the side panel's size in a frame,
// and a bar to pick a named state (states.ts) or jump to a screen. The frame is this page again
// with ?state=: it empties this origin's storage, seeds the state, and opens the real app as the
// extension's side panel, on stand-ins for the chain, the relayer and Safe's service.

import { render } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { openDb } from '../lib/db'
import { type PlayBuild, installPanel } from './chrome'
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
  await state.seed?.(db, w)
  db.close()
  const kept = Object.keys(await g.chrome.storage.session.get(null))
  report(id, 'seeded', { blocked, session: kept, standIn: g.browser === g.chrome })
  history.replaceState(null, '', `#${state.route}`)
  await import('../styles.css')
  const { App } = await import('../app')
  render(<App />, root)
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
.play .panel { grid-area: panel; resize: both; overflow: hidden; width: 360px; height: 690px; max-height: calc(100% - 2px); min-width: 280px; min-height: 300px; border: 1px solid #888; background: #fff; }
.play iframe { width: 100%; height: 100%; border: 0; display: block; }
.play p { color: #555; font-size: 12px; }
.play .notes { grid-area: notes; max-height: 100%; overflow-y: auto; }
.play .notes .for { color: #1b1d1f; margin: 0 0 6px; overflow-wrap: anywhere; }
.play .notes textarea { box-sizing: border-box; width: 100%; height: 320px; font: inherit; padding: 8px; border: 1px solid #888; border-radius: 4px; resize: vertical; }
.play .notes button { width: auto; margin-top: 8px; border-color: #888; background: #fff; }
.play .has-note::after { content: " •"; color: #b36f05; }
@media (max-width: 1040px) {
  .play { grid-template: "nav panel" minmax(0, 1fr) "notes panel" auto / minmax(0, 1fr) auto; }
  .play .notes textarea { height: 140px; }
}
`

/** The frame's route, as the app reads its own (app.tsx). */
const frameRoute = (w: Window) => decodeURIComponent(w.location.hash.replace(/^#/, '')) || '/'

/** Notes typed beside the frame, one for each state or screen (notes.ts), with the screen they
 * were typed on; the play server keeps them (vite.play.config.ts, /__play-notes), as the frame
 * empties this origin's storage. */
function NotesPad(props: { at: Where; frame: { current: HTMLIFrameElement | null }; onNotes: (n: Notes) => void }) {
  const [notes, setNotes] = useState<Notes | null>(null)
  const [status, setStatus] = useState('')
  const timer = useRef<ReturnType<typeof setTimeout>>()
  useEffect(() => {
    fetch('/__play-notes').then((r) => r.json()).then((saved: Notes) => { const n = byState(saved); setNotes(n); props.onNotes(n) }).catch(() => setNotes({}))
  }, [])
  async function save(n: Notes) {
    const r = await fetch('/__play-notes', { method: 'POST', body: JSON.stringify({ notes: n, md: notesMd(n) }) })
    setStatus(r.ok ? `Sent ${new Date().toTimeString().slice(0, 5)}: ${Object.keys(n).length} notes in app/play-notes.md` : 'Not saved: is the play server running?')
  }
  const key = noteKey(props.at)
  function type(text: string) {
    const next = { ...notes }
    if (text.trim()) next[key] = { text, screen: props.frame.current?.contentWindow?.location.hash.slice(1) || '/' }
    else delete next[key]
    setNotes(next)
    props.onNotes(next)
    setStatus('Typing…')
    clearTimeout(timer.current)
    timer.current = setTimeout(() => save(next).catch(() => setStatus('Not saved: is the play server running?')), 800)
  }
  if (!notes) return null
  // a route the list doesn't have shows as a route
  const listed = props.at.screen === null || !!screenOf(props.at.screen)
  return (
    <div class="notes">
      <h2>Notes</h2>
      <p class="for">Notes on: {listed ? <strong>{noteLabel(props.at)}</strong> : <code>{noteLabel(props.at)}</code>}</p>
      <textarea value={notes[key]?.text ?? ''} onInput={(e) => type((e.target as HTMLTextAreaElement).value)} placeholder="What to change here" />
      <button type="button" onClick={() => save(notes).catch(() => setStatus('Not saved: is the play server running?'))}>Send notes</button>
      <p>{status || 'Saved as you type. A dot in the list marks a state or a screen with a note.'}</p>
    </div>
  )
}

/** The bar and the frame. The picked state is in this page's #, so a reload keeps it. */
function Bar() {
  // the state the frame is seeded with; each pick starts the frame afresh, the same state again included
  const [seed, setSeed] = useState(() => ({ id: location.hash.slice(1) || STATES[0].id, n: 0 }))
  // where the list and the notes are: the picked state, then the screens the frame goes to
  const [at, setAt] = useState<Where>(() => ({ state: seed.id, screen: null }))
  const frameRef = useRef<HTMLIFrameElement>(null)
  const listRef = useRef<HTMLDivElement>(null)
  const [noted, setNoted] = useState<Notes>({})
  useEffect(() => listRef.current?.querySelector('.on')?.scrollIntoView({ block: 'nearest' }), [at])
  function pick(id: string) {
    history.replaceState(null, '', `#${id}`)
    setSeed((s) => ({ id, n: s.n + 1 }))
    setAt({ state: id, screen: null })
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
  return (
    <div class="play">
      <style>{CSS}</style>
      <nav>
        <h1>Winterlock: screens and states</h1>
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
        <div class="list" ref={listRef}>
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
        </div>
      </nav>
      <div class="panel">
        <iframe key={`${seed.id}/${seed.n}`} ref={frameRef} src={`/?state=${encodeURIComponent(seed.id)}`} title="Winterlock side panel" onLoad={(e) => watch(e.currentTarget)} />
      </div>
      <NotesPad at={at} frame={frameRef} onNotes={setNoted} />
    </div>
  )
}

// last: the bar reads CSS above as it renders
const root = document.getElementById('app')!
const query = new URLSearchParams(location.search)
const asked = query.get('state')
if (asked === null) render(<Bar />, root)
else
  frame(asked, query.get('ns')).catch((e) => {
    console.error(e)
    root.textContent = `play: ${e instanceof Error ? e.message : String(e)}`
  })
