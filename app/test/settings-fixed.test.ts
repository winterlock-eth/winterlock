// Settings in a flat wallet's build (lib/flat-networks.ts, flatBuild): the build sets the relayer and,
// on the test networks, each network's RPC (lib/relayer.ts, relayerUrl; lib/chain.ts, rpcUrlFor), so
// Settings shows them with no way to change them and one line saying so, and the relayer's fold
// names the hosted relayer as the default; elsewhere, as before. Settings is rendered into a small
// DOM (test/mini-dom.ts).

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { CHAINS, chainById, safeUrl } from '../src/lib/chains'
import { openDb, putSetting } from '../src/lib/db'
import { HOSTED_RELAYER } from '../src/lib/flat-relay'
import { putRelayerUrl } from '../src/lib/relayer'
import { DEFAULT_NODES } from '../src/lib/services'
import { Settings } from '../src/screens/settings'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const CHAIN = 11155111

// the panels under the outside services, which need a wallet session or this browser's lists, aren't
// what this tests
vi.mock('../src/screens/security', async (real) => ({ ...(await real<object>()), LockPanel: () => null }))
vi.mock('../src/screens/recipients', async (real) => ({ ...(await real<object>()), AddressBookSetting: () => null }))
vi.mock('../src/screens/warning-lists', async (real) => ({ ...(await real<object>()), WarningListsSetting: () => null }))
vi.mock('../src/screens/browser-storage', async (real) => ({ ...(await real<object>()), BrowserStorage: () => null }))

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/settings' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  // no network: nothing here reads a chain or a relayer
  vi.stubGlobal('fetch', async () => {
    throw new Error('offline')
  })
  vi.stubEnv('DEV', true)
  vi.stubEnv('VITE_FLAT_RPC', '')
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  vi.stubEnv(`VITE_FLAT_RPC_${CHAIN}`, '')
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
})

/** Settings in a browser whose Settings name a relayer and an RPC for Sepolia, once it has read them. */
async function settings() {
  const db = await openDb(new IDBFactory())
  await putRelayerUrl(db, 'https://relayer.example')
  await putSetting(db, `rpc:${CHAIN}`, 'https://rpc.example/key')
  const app: AppState = { env: { db, core: {} as never }, safeAccount: null, reload: async () => {} }
  root = doc.body.appendChild(doc.createElement('div'))
  await act(() => render(h(AppContext.Provider, { value: app }, h(Settings, { at: undefined })), root as never))
  for (let i = 0; i < 100 && (text('relayer-url') === '' || text(`rpc-host-${CHAIN}`) === '…' || !q('service-keeps-relayer')); i++)
    await act(() => new Promise((r) => setTimeout(r, 10)))
}
const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
const text = (id: string) => q(id)?.textContent ?? ''

describe('Settings in a flat wallet’s build', () => {
  it('on the test networks: the hosted relayer and the build’s RPC, shown, with nothing to change; the fold names the hosted relayer', async () => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    await settings()
    expect(text('relayer-url')).toBe(HOSTED_RELAYER)
    expect(q('relayer-edit')).toBeNull()
    expect(text('relayer-fixed')).toBe('This build sets the relayer.')
    expect(text(`rpc-host-${CHAIN}`)).toBe(safeUrl(chainById(CHAIN).defaultRpc))
    expect(doc.querySelectorAll('button').filter((b) => b.getAttribute('data-testid')?.startsWith('rpc-edit-'))).toEqual([])
    expect(text('rpc-fixed')).toBe('This build sets each network’s RPC.')
    expect(text('service-keeps-relayer')).toBe(`What the default relayer (${new URL(HOSTED_RELAYER).host}) keeps`)
    expect(q('service-other-relayer')).toBeNull()
    // the node's fold names the node read, as the panel does
    expect(text('service-more-rpc')).toContain(`This build sets the node: ${new URL(chainById(CHAIN).defaultRpc).host} on ${chainById(CHAIN).name}.`)
    // nothing to choose, so no link to a choice
    expect([q('service-to-networks'), q('service-to-relayer')]).toEqual([null, null])
  })

  it('on the test networks with a node of the build’s own: Outside services names that one, never the default or a main network’s (#320)', async () => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv(`VITE_FLAT_RPC_${CHAIN}`, 'https://node.example/key')
    await settings()
    const more = text('service-more-rpc')
    expect(more).toContain(`This build sets the node: node.example on ${chainById(CHAIN).name}.`)
    expect(more).not.toContain('/key')
    for (const c of CHAINS) expect(more).not.toContain(new URL(c.defaultRpc).host)
    expect(more).not.toContain('a node of your own')
  })

  it('on local Anvil: the relayer it names, shown, with nothing to change', async () => {
    vi.stubEnv('VITE_FLAT_RPC', 'http://127.0.0.1:8545')
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:8600')
    await settings()
    expect(text('relayer-url')).toBe('http://127.0.0.1:8600')
    expect(q('relayer-edit')).toBeNull()
    expect(text('relayer-fixed')).toBe('This build sets the relayer.')
    expect(q('service-to-relayer')).toBeNull()
  })

  it('elsewhere, as before: what Settings names, each with Change, and the fold says another relayer was chosen', async () => {
    await settings()
    expect(text('relayer-url')).toBe('https://relayer.example')
    expect(q('relayer-edit')).not.toBeNull()
    expect([q('relayer-fixed'), q('rpc-fixed')]).toEqual([null, null])
    expect(text(`rpc-host-${CHAIN}`)).toBe(safeUrl('https://rpc.example/key'))
    expect(q(`rpc-edit-${CHAIN}`)).not.toBeNull()
    expect(q('service-other-relayer')).not.toBeNull()
    expect(text('service-more-rpc')).toContain(DEFAULT_NODES.join(''))
    expect([q('service-to-networks'), q('service-to-relayer')].map((b) => !!b)).toEqual([true, true])
  })
})
