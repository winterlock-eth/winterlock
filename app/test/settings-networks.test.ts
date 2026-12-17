// Settings' Networks panel (#314): each network's node, and Change, which sets the node Settings
// reads. The flat wallet on the test networks reads its one network through the node its build
// names (lib/flat-networks.ts, flatRpcUrl), which Change can't set, so the panel is left out there,
// with Outside services' way to it ("Choose your own endpoint").
// Settings is called as a function with its hooks stood in, and its tree walked, the components in
// it left uncalled.

import type { VNode } from 'preact'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { Settings } from '../src/screens/settings'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useLayoutEffect: () => {},
  useRef: (current: unknown) => ({ current }),
  useContext: () => ({ env: { db: null } }),
  useMemo: (f: () => unknown) => f(),
  useCallback: (f: unknown) => f,
}))

type Node = VNode<Record<string, unknown>>
const nodes = (n: unknown): Node[] => {
  if (Array.isArray(n)) return n.flatMap(nodes)
  if (!n || typeof n !== 'object' || !('props' in n)) return []
  const v = n as Node
  return [v, ...nodes(v.props.children)]
}
const panels = () => nodes(Settings({})).filter((n) => n.props.testid === 'networks-panel')
/** Outside services' button to the panel, under the RPC's entry */
const toPanel = () => {
  const [outside] = nodes(Settings({})).filter((n) => typeof n.type === 'function' && n.type.name === 'OutsideServices')
  return nodes((outside.type as (p: unknown) => unknown)(outside.props)).filter((n) => n.props['data-testid'] === 'service-to-networks')
}

afterEach(() => vi.unstubAllEnvs())

describe('Settings’ Networks panel (#314)', () => {
  it('shows in the extension’s wallet, a node and Change for each network', () => {
    expect(panels()).toHaveLength(1)
    expect(toPanel()).toHaveLength(1)
  })

  it('is left out in the flat wallet on the test networks, whose node a setting can’t change', () => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    expect(panels()).toEqual([])
    expect(toPanel()).toEqual([])
  })
})
