// "Send it yourself" for a management call (screens/own-manage.tsx): the fold runs the screen's
// own flow on a connection for the person's own account, shows the call the flow hands out with the
// time it has left, and looks at the chain again without signing. Nothing renders preact: the
// component is called as a function, as in own-send.test.ts.

import { type Hex, encodeFunctionData, getAddress, zeroAddress, zeroHash } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'

const hooks = vi.hoisted(() => ({ effects: [] as (() => void | (() => void))[], n: 0, seed: new Map<number, unknown>(), sets: [] as [number, unknown][] }))
const { LOCAL } = vi.hoisted(() => ({ LOCAL: { chain: 84532, relayer: 'https://relayer.example', testnet: true, send: async () => { throw new Error('Direct sends are disabled on the test networks.') } } }))
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const i = hooks.n++
    return [hooks.seed.has(i) ? hooks.seed.get(i) : typeof v === 'function' ? (v as () => unknown)() : v, (x: unknown) => { hooks.sets.push([i, x]) }]
  },
  useEffect: (f: () => void | (() => void)) => { hooks.effects.push(f) },
  useLayoutEffect: () => {},
  useRef: (v: unknown) => ({ current: v }),
  useContext: () => undefined,
  useId: () => 'id',
}))
vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: vi.fn(async () => LOCAL),
}))

import { type Local, OWNER_ABI, connectFlat } from '../src/lib/flat-owner'
import { clockTime } from '../src/lib/flat-refusals'
import { OWN_MANAGE_TEXTS as T, type OwnCallOf, OwnCallReady, OwnNotSent } from '../src/lib/own-manage'
import { callJson, sendPageLink } from '../src/lib/own-send'
import { MULTISEND, multiSendData } from '../src/lib/safe'
import { OwnManage } from '../src/screens/own-manage'

const OWNER = getAddress('0x0a0a00000000000000000000000000000000cafe')
const DEADLINE = 1_800_003_600n
const NOW = 1_800_000_000_000
const NO_KEY = { profile: zeroHash, material: zeroHash, scope: zeroAddress, start: 0n, height: 0, rights: 0 }
const edit = (row: bigint, deadline = DEADLINE): Hex =>
  encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, row, NO_KEY, { deadline, proof: '0x1234' }, '0x', 0n] })
const CALL: OwnCallOf = { chain: 84532, to: OWNER, data: edit(1n << 64n) }

type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const one = (tree: unknown, id: string) => find(tree, (n) => n.props['data-testid'] === id)[0]
/** The first node with `id`, its parts not called: a component's own props are there. */
const part = (n: unknown, id: string): Node | undefined => {
  if (Array.isArray(n)) return n.map((c) => part(c, id)).find(Boolean)
  if (!isNode(n)) return
  if (n.props.testid === id || n.props['data-testid'] === id) return n
  return part(n.props.children, id)
}

/** useAction's states come first in a component (ui.tsx): step, error, busy, started, ctl. Then the fold's own. */
const ERROR = 1
const CALL_STATE = 5
const NOTE_STATE = 6
const flush = () => new Promise((r) => setTimeout(r, 0))

type Props = Parameters<typeof OwnManage>[0]
const draw = (more: Partial<Props> = {}) => {
  hooks.n = 0
  hooks.effects.length = 0
  const props: Props = { flow: vi.fn(async () => {}), onDone: vi.fn(), ...more }
  const drawn = OwnManage(props)
  // the fold's own effects, before its parts are called
  const effects = [...hooks.effects]
  return { drawn, tree: expand(drawn), props, effects }
}
const press = (tree: unknown, id: string) => (one(tree, id).props.onClick as () => void)()

beforeEach(() => {
  hooks.seed.clear()
  hooks.sets.length = 0
  hooks.n = 0
  vi.mocked(connectFlat).mockClear()
  vi.spyOn(Date, 'now').mockReturnValue(NOW)
})
afterEach(() => {
  vi.restoreAllMocks()
  vi.unstubAllEnvs()
})

describe('the fold "Send it yourself" of a management call', () => {
  it('is closed, says what it is, and shows no call before the person asks', () => {
    const { tree, props } = draw()
    expect(one(tree, 'own-manage').props.open).toBe(false)
    expect(text(one(tree, 'own-manage').props.children as unknown)).toContain('Send it yourself')
    expect(text(one(tree, 'own-manage-what'))).toBe('An ordinary account of yours can send this in the relayer’s place. It is signed as usual, and that account pays the network fee. The relayer is not asked.')
    expect(text(one(tree, 'own-manage-prepare'))).toBe('Sign and prepare it for my account')
    expect(one(tree, 'own-manage-call')).toBeUndefined()
    expect(props.flow).not.toHaveBeenCalled()
    expect(connectFlat).not.toHaveBeenCalled()
    // open after the relayer failed; where the signing is done before, the button only prepares; a network in its title
    const words = draw({ open: true, signed: true, network: 'Base Sepolia', testid: 'words-own' }).tree
    expect(one(words, 'words-own').props.open).toBe(true)
    expect(text(one(words, 'words-own'))).toContain('Send it yourself · Base Sepolia')
    expect(text(one(words, 'own-manage-prepare'))).toBe('Prepare it for my account')
    expect(text(one(words, 'own-manage-what'))).toBe('An ordinary account of yours can send this in the relayer’s place, as you approved it. That account pays the network fee. The relayer is not asked.')
  })

  it('runs the screen’s flow for the own account at the button, and takes the call it hands out', async () => {
    const seen: Local[] = []
    const flow = vi.fn(async (local: Local) => {
      seen.push(local)
      await local.send(CALL.to, CALL.data)
    })
    const { tree, props } = draw({ flow })
    press(tree, 'own-manage-prepare')
    await flush()
    expect(flow).toHaveBeenCalledOnce()
    // no relayer, and it may sign
    expect([seen[0].own, seen[0].relayer, seen[0].chain]).toEqual(['send', undefined, 84532])
    expect(hooks.sets).toContainEqual([CALL_STATE, { ...CALL, deadline: DEADLINE }])
    expect(hooks.sets.some(([i, v]) => i === ERROR && v)).toBe(false)
    expect(props.onDone).not.toHaveBeenCalled()
  })

  it('tells the screen where the flow finds nothing left to do, and shows its refusal otherwise', async () => {
    const done = draw()
    press(done.tree, 'own-manage-prepare')
    await flush()
    expect(done.props.onDone).toHaveBeenCalledOnce()
    hooks.sets.length = 0
    const refused = draw({ flow: vi.fn(async () => { throw new Error('This device’s keys changed. Open your devices again.') }) })
    press(refused.tree, 'own-manage-prepare')
    await flush()
    expect(hooks.sets).toContainEqual([ERROR, 'This device’s keys changed. Open your devices again.'])
    expect(refused.props.onDone).not.toHaveBeenCalled()
    expect(hooks.sets.some(([i, v]) => i === CALL_STATE && v)).toBe(false)
  })

  it('does nothing while the screen is busy', () => {
    const { tree, props } = draw({ disabled: true })
    expect(one(tree, 'own-manage-prepare').props.disabled).toBe(true)
    press(tree, 'own-manage-prepare')
    expect(props.flow).not.toHaveBeenCalled()
  })

  it('shows the network, the address, the data to copy and until when it is valid', () => {
    vi.stubEnv('VITE_SEND_PAGE', 'https://site.example/send/')
    hooks.seed.set(CALL_STATE, { ...CALL, deadline: DEADLINE })
    const { drawn, tree, effects } = draw()
    expect(one(tree, 'own-manage').props.open).toBe(true)
    expect(one(tree, 'own-manage-call').props['data-chain']).toBe(84532)
    expect(text(one(tree, 'own-manage-call'))).toContain('Send this from an account of yours on Base Sepolia to the address below, with no ETH attached:')
    expect(text(one(tree, 'own-manage-to'))).toContain(OWNER)
    const bytes = (CALL.data.length - 2) / 2
    expect(one(tree, 'own-manage-data').props['data-bytes']).toBe(bytes)
    expect(text(one(tree, 'own-manage-data'))).toContain(`Data · ${bytes} bytes`)
    // an hour from now, by the person's own clock
    const at = clockTime(new Date(Number(DEADLINE) * 1000))
    expect(at).toMatch(/^\d\d:\d\d$/)
    expect(text(one(tree, 'own-manage-until'))).toBe(`Valid until ${at}: 60 minutes left. Anyone who has this data can send it until then, also after you leave this screen. Only another change to your wallet’s keys that lands first ends it earlier.`)
    expect(one(tree, 'own-manage-until').props['data-over']).toBe('false')
    // the exact bytes to the copy buttons, and the page's link in a new tab without a referrer
    expect(part(drawn, 'own-manage-copy-data')!.props.text).toBe(CALL.data)
    expect(part(drawn, 'own-manage-copy-all')!.props.text).toBe(callJson(CALL))
    expect(one(tree, 'own-manage-page').props).toMatchObject({ href: sendPageLink('https://site.example/send/', CALL), target: '_blank', rel: 'noopener noreferrer' })
    expect(text(one(tree, 'own-manage-check'))).toBe('Check the chain')
    expect(one(tree, 'own-manage-prepare')).toBeUndefined()
    // the time left counts down while it is shown: a timer each second, ended with the fold.
    // And the screen hears that a call shows, for its own lines about who pays.
    expect(effects).toHaveLength(2)
    const timers = vi.spyOn(globalThis, 'setInterval').mockReturnValue(7 as never)
    const cleared = vi.spyOn(globalThis, 'clearInterval').mockImplementation(() => {})
    const end = effects[0]() as () => void
    expect(timers.mock.calls.map(([, ms]) => ms)).toEqual([1000])
    end()
    expect(cleared).toHaveBeenCalledWith(7)
    const onCall = vi.fn()
    draw({ onCall }).effects[1]()
    expect(onCall.mock.calls).toEqual([[DEADLINE]])
    // and that none shows
    hooks.seed.clear()
    draw({ onCall }).effects[1]()
    expect(onCall.mock.calls).toEqual([[DEADLINE], [undefined]])
    hooks.seed.set(CALL_STATE, { ...CALL, deadline: DEADLINE })
    // no page named by the build: no link
    vi.stubEnv('VITE_SEND_PAGE', '')
    expect(one(draw().tree, 'own-manage-page')).toBeUndefined()
  })

  it('looks at the chain without signing: the same call is not there yet, and the screen hears when it is', async () => {
    hooks.seed.set(CALL_STATE, { ...CALL, deadline: DEADLINE })
    const seen: Local[] = []
    const again = draw({ flow: vi.fn(async (local: Local) => {
      seen.push(local)
      throw new OwnCallReady(CALL)
    }) })
    press(again.tree, 'own-manage-check')
    await flush()
    expect([seen[0].own, seen[0].relayer]).toEqual(['check', undefined])
    expect(hooks.sets).toContainEqual([NOTE_STATE, 'It isn’t on the chain yet.'])
    expect(again.props.onDone).not.toHaveBeenCalled()
    // nothing signed and nothing handed out: the same
    hooks.sets.length = 0
    const unsigned = draw({ flow: vi.fn(async () => { throw new OwnNotSent() }) })
    press(unsigned.tree, 'own-manage-check')
    await flush()
    expect(hooks.sets).toContainEqual([NOTE_STATE, 'It isn’t on the chain yet.'])
    expect(hooks.sets.some(([i, v]) => i === CALL_STATE && v === undefined)).toBe(false)
    // the wallet's keys changed since: what is shown no longer counts
    hooks.sets.length = 0
    const moved = draw({ flow: vi.fn(async () => { throw new OwnNotSent(true) }) })
    press(moved.tree, 'own-manage-check')
    await flush()
    expect(hooks.sets).toContainEqual([CALL_STATE, undefined])
    expect(hooks.sets).toContainEqual([NOTE_STATE, 'Your wallet’s keys changed since this was signed. Prepare what is left again.'])
    // on the chain: the call goes, and the screen hears
    hooks.sets.length = 0
    const there = draw()
    press(there.tree, 'own-manage-check')
    await flush()
    expect(hooks.sets).toContainEqual([CALL_STATE, undefined])
    expect(there.props.onDone).toHaveBeenCalledOnce()
  })

  it('shows a batch’s earliest deadline, and after it only the way to prepare again', () => {
    const batch: OwnCallOf = { chain: 84532, to: MULTISEND.address, data: multiSendData([
      { to: OWNER, value: 0n, data: edit(1n << 64n, DEADLINE + 50n) }, { to: OWNER, value: 0n, data: edit((1n << 64n) + 2n, DEADLINE - 3000n) },
    ]) }
    hooks.seed.set(CALL_STATE, { ...batch, deadline: DEADLINE - 3000n })
    const soon = draw().tree
    expect(text(one(soon, 'own-manage-until'))).toContain('10 minutes left')
    // past it: no copy, no link, no look; prepare it again
    vi.mocked(Date.now).mockReturnValue(NOW + 601_000)
    const { drawn, tree } = draw()
    expect(one(tree, 'own-manage-until').props['data-over']).toBe('true')
    expect(text(one(tree, 'own-manage-until'))).toMatch(/^It was valid until .*\. That time is over: prepare it again\.$/)
    expect(part(drawn, 'own-manage-copy-data')).toBeUndefined()
    expect(one(tree, 'own-manage-check')).toBeUndefined()
    expect(text(one(tree, 'own-manage-prepare'))).toBe(T.prepare)
  })
})
