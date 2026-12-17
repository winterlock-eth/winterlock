// The play page's bar (src/play/notes.ts): the list follows the frame from screen to screen, and
// the notes are kept under a state's id, a screen's route or an open decision's id.

import { afterEach, describe, expect, it, vi } from 'vitest'
import { decisionKey } from '../src/play/decisions'
import { byState, follow, noteKey, noteLabel, notesMd } from '../src/play/notes'
import { SCREENS, STATES } from '../src/play/states'
import { CHAIN, SAFE } from '../src/play/world'

const safe = `/safe/${CHAIN}/${SAFE}`
const withRoute = (route: string) => STATES.filter((s) => s.route === route).map((s) => s.id)
const note = (text: string, screen = '/') => ({ text, screen })

afterEach(() => vi.useRealTimers())

describe('play bar: following the frame', () => {
  it('(a) the current state stays on its own route, which many states share', () => {
    expect(withRoute('/').length).toBeGreaterThan(10)
    for (const state of ['home', 'site-connect', 'wallet']) expect(follow({ state, screen: null }, '/')).toEqual({ state, screen: null })
    // back from a screen to the state's route: the state again, not the Home screen
    expect(follow({ state: 'home', screen: '/settings' }, '/')).toEqual({ state: 'home', screen: null })
    expect(follow({ state: 'settings', screen: null }, '/settings')).toEqual({ state: 'settings', screen: null })
  })

  it('(b) the one state with the route, before the SCREENS entry with it', () => {
    expect(withRoute(`${safe}/owners`)).toEqual(['owners'])
    expect(SCREENS.some(([, r]) => r === `${safe}/owners`)).toBe(true)
    expect(follow({ state: 'home', screen: null }, `${safe}/owners`)).toEqual({ state: 'owners', screen: null })
    expect(withRoute(`${safe}/details`)).toEqual(['details'])
    expect(follow({ state: 'home', screen: '/settings' }, `${safe}/details`)).toEqual({ state: 'details', screen: null })
    // an address in other letters is the same route
    expect(follow({ state: 'home', screen: null }, `${safe}/details`.toLowerCase())).toEqual({ state: 'details', screen: null })
  })

  it('(c) the SCREENS entry with the route, the state kept, where more states than one have it or none', () => {
    expect(withRoute('/settings').sort()).toEqual(['security-settings', 'settings', 'settings-first', 'settings-notify', 'settings-notify-off'])
    const settings = follow({ state: 'home', screen: null }, '/settings')
    expect(settings).toEqual({ state: 'home', screen: '/settings' })
    expect([noteKey(settings), noteLabel(settings)]).toEqual(['screen:/settings', 'Settings'])
    expect(follow({ state: 'site-connect', screen: null }, '/dapp')).toEqual({ state: 'site-connect', screen: '/dapp' })
    // from a state on another route to /: the Home screen, as / is many states'
    const home = follow({ state: 'settings', screen: null }, '/')
    expect([home, noteLabel(home)]).toEqual([{ state: 'settings', screen: '/' }, 'Home'])
  })

  it('(d) a route the list doesn’t have: the state kept, the notes on the route', () => {
    const route = `${safe}/send/5`
    const at = follow({ state: 'home', screen: null }, route)
    expect(at).toEqual({ state: 'home', screen: route })
    expect([noteKey(at), noteLabel(at)]).toEqual([`screen:${route}`, route])
    // from there back to the state's route
    expect(follow(at, '/')).toEqual({ state: 'home', screen: null })
  })

  it('a screen picked from the list stays, where its route is also a state’s', () => {
    expect(follow({ state: 'home', screen: `${safe}/owners` }, `${safe}/owners`)).toEqual({ state: 'home', screen: `${safe}/owners` })
  })
})

describe('play bar: the notes’ keys', () => {
  it('a state’s notes are under its id, a screen’s under screen:<route>', () => {
    expect(noteKey({ state: 'home', screen: null })).toBe('home')
    expect(noteLabel({ state: 'home', screen: null })).toBe(STATES.find((s) => s.id === 'home')!.label)
    expect(noteKey({ state: 'home', screen: '/settings' })).toBe('screen:/settings')
  })

  it('notes saved before load as they did: by state, the earlier looks’ read as the state’s; screens’ as they are', () => {
    const saved = {
      home: note('home'),
      'sign|rich': note('sign rich'),
      'sign|lean': note('sign lean'),
      'waiting|lean': note('waiting lean'),
      'send|other': note('an unknown look'),
      'screen:/dapp': note('requests'),
    }
    expect(byState(saved)).toEqual({ home: note('home'), sign: note('sign rich'), waiting: note('waiting lean'), 'screen:/dapp': note('requests') })
    expect(byState({ 'sign|lean': note('lean'), sign: note('own') })).toEqual({ sign: note('own') })
    expect(byState(saved)[noteKey({ state: 'home', screen: null })]).toEqual(note('home'))
  })

  it('notesMd: the states’ notes, then the screens’ by route, the listed ones with their labels', () => {
    vi.useFakeTimers({ now: new Date('2026-12-13T10:30:00Z') })
    const md = notesMd({
      'screen:/settings': note('settings note', '/settings'),
      home: note('home note\n'),
      [`screen:${safe}/send/5`]: note('replacement note', `${safe}/send/5`),
      'screen:/dapp': note('  '),
      sign: note('sign note', '/x'),
    })
    const home = STATES.find((s) => s.id === 'home')!.label
    const sign = STATES.find((s) => s.id === 'sign')!.label
    expect(md).toBe(
      [
        `# Play notes`,
        ``,
        `Saved 2026-12-13 10:30 UTC. One section per state, then the screens noted apart from a state, then the open decisions; "screen" is the frame's route when the note was last typed.`,
        ``,
        `## ${home} (\`home\`), screen: \`/\``,
        ``,
        `home note`,
        ``,
        `## ${sign} (\`sign\`), screen: \`/x\``,
        ``,
        `sign note`,
        ``,
        `## Screens`,
        ``,
        `### \`${safe}/send/5\``,
        ``,
        `replacement note`,
        ``,
        `### Settings: \`/settings\``,
        ``,
        `settings note`,
        ``,
      ].join('\n'),
    )
    expect(notesMd({ home: note('only a state') })).not.toContain('## Screens')
  })

  it('a decision’s note is under decision:<id>, apart from the state its view shows', () => {
    expect(decisionKey('Q3')).toBe('decision:Q3')
    expect(decisionKey('Q3')).not.toBe(noteKey({ state: 'safe-check', screen: null }))
    // notes saved before decisions, and a decision's, read back as they were
    const saved = { 'safe-check': note('the state'), 'decision:Q3': { ...note('the decision', '/join/x'), title: 'Rows' }, 'screen:/dapp': note('requests') }
    expect(byState(saved)).toEqual(saved)
  })

  it('notesMd: a section per decision, by id, after the screens, with the title kept with its note', () => {
    vi.useFakeTimers({ now: new Date('2026-12-13T10:30:00Z') })
    const home = STATES.find((s) => s.id === 'home')!.label
    const md = notesMd({
      [decisionKey('Q10')]: { ...note('ten'), title: 'Ten' },
      home: note('home note'),
      [decisionKey('Q3')]: { ...note('take the second\n'), title: 'The Safe check’s signer rows' },
      [decisionKey('Q4')]: note('no title kept'),
      [decisionKey('Q5')]: { ...note('   '), title: 'empty' },
      'screen:/settings': note('settings note', '/settings'),
    })
    expect(md.split('\n').slice(4)).toEqual([
      `## ${home} (\`home\`), screen: \`/\``,
      ``,
      `home note`,
      ``,
      `## Screens`,
      ``,
      `### Settings: \`/settings\``,
      ``,
      `settings note`,
      ``,
      `## Decision Q3: The Safe check’s signer rows`,
      ``,
      `take the second`,
      ``,
      `## Decision Q4`,
      ``,
      `no title kept`,
      ``,
      `## Decision Q10: Ten`,
      ``,
      `ten`,
      ``,
    ])
  })

  it('notesMd leaves no note out: a key no state, screen or decision has is under Other notes', () => {
    const md = notesMd({ 'gone-state': note('kept', '/x'), home: note('home note') })
    expect(md).toContain('## Other notes\n\n### `gone-state`, screen: `/x`\n\nkept\n')
    expect(notesMd({ home: note('only a state') })).not.toContain('## Other notes')
  })
})
