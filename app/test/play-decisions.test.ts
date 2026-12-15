// The play page's open decisions (src/play/decisions.ts): the decisions file as read, the order its
// views step in, and what the page's link asks for.

import { describe, expect, it } from 'vitest'
import { MAX_WIDTH, MIN_WIDTH, type Decision, parseDecisions, parseLink, spots, step, viewLabel, widthOf } from '../src/play/decisions'
import { STATES } from '../src/play/states'

const ids = STATES.map((s) => s.id)
const read = (data: unknown) => parseDecisions(JSON.stringify(data), ids)

const Q3 = {
  id: 'Q3',
  title: 'The Safe check’s signer rows',
  question: 'One line or two?',
  recommendation: 'One line.',
  views: [{ state: 'safe-check', width: 320, note: 'the rows under the picture' }, { state: 'safe-check', width: 360 }],
}

describe('play decisions: the file', () => {
  it('no file: no decisions and nothing wrong', () => {
    expect(parseDecisions(null, ids)).toEqual({ list: [], problems: [] })
  })

  it('a valid file, as written', () => {
    const q4 = { id: 'Q4', title: 'Home', question: 'q', recommendation: 'r', views: [{ state: 'home' }] }
    expect(read([Q3, q4])).toEqual({ list: [Q3, q4], problems: [] })
    // a missing field reads as empty; a note of spaces as none
    expect(read([{ id: 'Q5', views: [{ state: 'home', note: '  ' }] }, { id: 'Q6' }])).toEqual({
      list: [
        { id: 'Q5', title: '', question: '', recommendation: '', views: [{ state: 'home' }] },
        { id: 'Q6', title: '', question: '', recommendation: '', views: [] },
      ],
      problems: [],
    })
  })

  it('a file that isn’t JSON, or isn’t a list: no decisions, and why', () => {
    const notJson = parseDecisions('[{"id": "Q3",', ids)
    expect(notJson.list).toEqual([])
    expect(notJson.problems).toHaveLength(1)
    expect(notJson.problems[0]).toMatch(/^app\/play-decisions\.json isn’t JSON: /)
    expect(read({ Q3 })).toEqual({ list: [], problems: ['app/play-decisions.json isn’t a list of decisions'] })
    expect(parseDecisions('', ids).problems[0]).toMatch(/isn’t JSON/)
  })

  it('an entry or a view that can’t be read is left out and named; the rest is kept', () => {
    const { list, problems } = read([
      'Q1',
      { title: 'no id' },
      { id: 'Q 2' },
      Q3,
      { ...Q3, title: 'again' },
      {
        id: 'Q7',
        title: 7,
        question: 'q',
        views: [{ state: 'no-such-state', width: 320 }, { state: 'home', width: 100 }, { state: 'home', width: '360' }, 'home', { state: 'sign', width: 400.5 }],
      },
      { id: 'Q8', views: { state: 'home' } },
    ])
    expect(list.map((d) => d.id)).toEqual(['Q3', 'Q7', 'Q8'])
    expect(list[0]).toEqual(Q3)
    expect(list[1]).toEqual({ id: 'Q7', title: '', question: 'q', recommendation: '', views: [{ state: 'home' }, { state: 'home', width: 360 }, { state: 'sign' }] })
    expect(list[2].views).toEqual([])
    expect(problems).toEqual([
      'Entry 1: no id (letters, digits, “.”, “_” or “-”)',
      'Entry 2: no id (letters, digits, “.”, “_” or “-”)',
      'Entry 3: no id (letters, digits, “.”, “_” or “-”)',
      'Q3: a second decision with this id, left out',
      'Q7, view 1: no play state “no-such-state”',
      `Q7, view 2: width 100 isn’t from ${MIN_WIDTH} to ${MAX_WIDTH} px, the frame keeps its width`,
      'Q7, view 4: no play state “”',
      `Q7, view 5: width 400.5 isn’t from ${MIN_WIDTH} to ${MAX_WIDTH} px, the frame keeps its width`,
      'Q7: its title isn’t text',
      'Q8: its views aren’t a list',
    ])
  })

  it('a view’s button: its state, its width and its note', () => {
    expect(Q3.views.map(viewLabel)).toEqual(['safe-check · 320 px — the rows under the picture', 'safe-check · 360 px'])
    expect(viewLabel({ state: 'home', note: 'the bar' })).toBe('home — the bar')
  })
})

describe('play decisions: Previous and Next', () => {
  const list = read([Q3, { id: 'Q4' }, { id: 'Q5', views: [{ state: 'home' }] }]).list as Decision[]

  it('step through every view of every decision in order, none past either end', () => {
    expect(spots(list)).toEqual([
      { id: 'Q3', view: 0 },
      { id: 'Q3', view: 1 },
      { id: 'Q5', view: 0 },
    ])
    expect(step(list, { id: 'Q3', view: 0 }, 1)).toEqual({ id: 'Q3', view: 1 })
    expect(step(list, { id: 'Q3', view: 1 }, 1)).toEqual({ id: 'Q5', view: 0 })
    expect(step(list, { id: 'Q5', view: 0 }, -1)).toEqual({ id: 'Q3', view: 1 })
    expect(step(list, { id: 'Q5', view: 0 }, 1)).toBeNull()
    expect(step(list, { id: 'Q3', view: 0 }, -1)).toBeNull()
  })

  it('from a decision without views, the nearest view on either side', () => {
    expect(step(list, { id: 'Q4', view: -1 }, 1)).toEqual({ id: 'Q5', view: 0 })
    expect(step(list, { id: 'Q4', view: -1 }, -1)).toEqual({ id: 'Q3', view: 1 })
  })
})

describe('play decisions: the page’s link', () => {
  it('#<state> as before; &w= after it, or ?w=, sets the frame’s width', () => {
    expect(parseLink('', '')).toEqual({ state: null, decision: null, width: null })
    expect(parseLink('', '#safe-check')).toEqual({ state: 'safe-check', decision: null, width: null })
    expect(parseLink('', '#safe-check&w=320')).toEqual({ state: 'safe-check', decision: null, width: 320 })
    expect(parseLink('?w=400', '#home')).toEqual({ state: 'home', decision: null, width: 400 })
    // the hash's width before the query's
    expect(parseLink('?w=400', '#home&w=320').width).toBe(320)
    expect(parseLink('', '#w=320')).toEqual({ state: null, decision: null, width: 320 })
  })

  it('?decision= opens the decisions on that one', () => {
    expect(parseLink('?decision=Q3', '')).toEqual({ state: null, decision: 'Q3', width: null })
    expect(parseLink('?decision=Q3&w=320', '')).toEqual({ state: null, decision: 'Q3', width: 320 })
    expect(parseLink('?decision=', '').decision).toBeNull()
  })

  it('a width that isn’t a whole number of px in range is left out', () => {
    for (const w of ['abc', '320px', '-320', '3.5', '0', String(MIN_WIDTH - 1), String(MAX_WIDTH + 1), '']) expect(parseLink('', `#home&w=${w}`).width).toBeNull()
    expect([widthOf(String(MIN_WIDTH)), widthOf(MAX_WIDTH), widthOf(360), widthOf(360.5), widthOf(null)]).toEqual([MIN_WIDTH, MAX_WIDTH, 360, null, null])
  })
})
