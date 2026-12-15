// The offline phone named where it holds the keys (#109): on the companion's path the signer
// screen's lines say "your phone's key", elsewhere "this browser's key". The screen is rendered once,
// before anything is read, by calling it with Preact's hooks standing still.

import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { ADMIN_KEYS, type AdminDeviceRecord } from '../src/lib/db'
import { AdminHome, TEXTS } from '../src/screens/admin'
import { randAddress } from './helpers'

const app = vi.hoisted(() => ({ state: {} as unknown }))

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useRef: (current: unknown) => ({ current }),
  useContext: () => app.state,
}))

type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))

/** This browser's record under an AdminOwner: its key in slot 2 by operation 3, or the phone's. */
function device(txDevice: 'browser' | 'phone'): AdminDeviceRecord {
  return {
    id: 'this',
    kind: 'admin',
    keys: ADMIN_KEYS,
    owner: getAddress(randAddress()),
    firstAdmin: { verifier: randAddress(), key: `0x${'11'.repeat(32)}` },
    adminDevice: txDevice === 'phone' ? 'phone' : 'browser',
    txDevice,
    publicKey: `0x${'22'.repeat(32)}`,
    slot: 2,
    setting: 3,
    createdAt: 0,
  } as AdminDeviceRecord
}

/** The signer screen's Details, before the slots are read. */
function details(dev: AdminDeviceRecord) {
  app.state = { env: {}, adminDevice: dev, earlierOwner: false }
  const [fold] = find(AdminHome({ back: '/' }), (n) => n.props['data-testid'] === 'owner-device-details')
  return text(fold)
}

describe('the signer screen names the device that holds the key (#109)', () => {
  it('the slot line: your phone’s key where the phone holds the keys', () => {
    expect(TEXTS.slot(2, 3, true)).toBe('Your phone’s key is in your Winterlock signer’s slot 2, put there by admin operation 3.')
    const said = details(device('phone'))
    expect(said).toContain(TEXTS.slot(2, 3, true))
    expect(said).not.toMatch(/browser’s key/)
  })

  it('this browser’s key where this browser holds it', () => {
    expect(TEXTS.slot(2, 3)).toBe('This browser’s key is in your Winterlock signer’s slot 2, put there by admin operation 3.')
    expect(details(device('browser'))).toContain(TEXTS.slot(2, 3))
  })
})
