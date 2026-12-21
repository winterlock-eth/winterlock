// Where the screens send the member to Settings, then Networks, for another RPC endpoint: only where
// Settings can change it. The test networks' build sets each network's RPC (lib/chain.ts, rpcUrlFor),
// and Settings shows it with nothing to change (test/settings-fixed.test.ts), so there the sentences
// leave that part out. Elsewhere they say the way in words, never with "→" (#203). The balance
// changes' box is rendered into a small DOM (test/mini-dom.ts).

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { HttpRequestError, getAddress, toHex } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { NETWORKS_STAND_IN, ctxFor, forgetContexts } from '../src/lib/chain'
import { chainById } from '../src/lib/chains'
import { openDb, putSetting } from '../src/lib/db'
import { chainTrouble } from '../src/lib/rpc-errors'
import { safeTx } from '../src/lib/safe'
import { BalanceChanges } from '../src/screens/balance-changes'
import { freshDb } from './helpers'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const CHAIN = 11155111
const NODE = 'http://127.0.0.1:9545'

// what the estimate answers, set by each test (lib/balance-changes.ts, estimate)
const answer = vi.hoisted(() => ({ estimate: async (): Promise<unknown> => null }))
vi.mock('../src/lib/balance-changes', async (real) => ({ ...(await real<object>()), estimate: () => answer.estimate() }))

/** The test networks' build, its RPC for Sepolia a node on this machine. */
function testNetworksBuild() {
  vi.stubEnv('DEV', true)
  vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
  vi.stubEnv(`VITE_FLAT_RPC_${CHAIN}`, NODE)
}

beforeEach(() => {
  vi.stubEnv('VITE_FLAT_NETWORKS', '')
})
afterEach(() => {
  forgetContexts()
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
})

describe('an endpoint’s refusal on a screen', () => {
  const down = new HttpRequestError({ url: NODE, details: 'fetch failed' })

  it('says where to set another endpoint where Settings can change it', () => {
    expect(chainTrouble(down)).toBe('Your RPC endpoint didn’t answer. You can set another one in Settings, then Networks.')
  })

  it('in the test networks’ build, only what happened', () => {
    testNetworksBuild()
    expect(chainTrouble(down)).toBe('Your RPC endpoint didn’t answer.')
  })
})

describe('a node on another chain', () => {
  /** A node that answers eth_chainId with chain 1. */
  const elsewhere = () =>
    vi.stubGlobal('fetch', async (_: string, init: { body: string }) => {
      const body = JSON.parse(init.body) as { id: number }
      return new Response(JSON.stringify({ jsonrpc: '2.0', id: body.id, result: toHex(1) }), { headers: { 'content-type': 'application/json' } })
    })

  it('is to be changed in Settings where Settings can change it', async () => {
    elsewhere()
    const { db } = await freshDb()
    await putSetting(db, `rpc:${CHAIN}`, NODE)
    await expect(ctxFor(db, CHAIN)).rejects.toThrow(`The RPC at ${NODE} is chain 1, not Sepolia: change it in Settings.`)
  })

  it('in the test networks’ build, is said as it is', async () => {
    testNetworksBuild()
    elsewhere()
    const { db } = await freshDb()
    await expect(ctxFor(db, CHAIN)).rejects.toThrow(new Error(`The RPC at ${NODE} is chain 1, not Sepolia.`))
  })
})

describe('the balance changes’ box without an estimate', () => {
  let doc: MiniDocument
  let root: MiniElement
  beforeEach(() => {
    doc = new MiniDocument()
    const page = new MiniNode(null)
    vi.stubGlobal('document', doc)
    vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
    vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
    // the network read as the play page reads it, with nothing asked of a node
    NETWORKS_STAND_IN.push({ chain: CHAIN, as: CHAIN, ctx: async () => ({ chain: chainById(CHAIN), rpcUrl: 'https://rpc.example/', client: {} as never }) })
  })
  afterEach(async () => {
    await act(() => render(null, root as never))
    NETWORKS_STAND_IN.splice(0)
  })

  /** The box once its estimate has answered, and what it reads, the tips' text left out. */
  async function box() {
    const db = await openDb(new IDBFactory())
    const app: AppState = { env: { db, core: {} as never }, safeAccount: null, reload: async () => {} }
    root = doc.body.appendChild(doc.createElement('div'))
    const tx = safeTx({ to: getAddress('0x00000000000000000000000000000000000000b0'), value: 1n, nonce: 0n })
    await act(() => render(h(AppContext.Provider, { value: app }, h(BalanceChanges, { chain: CHAIN, safe: getAddress('0x00000000000000000000000000000000000000a0'), tx })), root as never))
    const el = () => doc.querySelector('[data-testid="balance-changes-not-run"]')
    for (let i = 0; i < 100 && !el(); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
    const p = el()!
    const tips = p.querySelectorAll('.term__tip').map((t) => t.textContent)
    return { text: tips.reduce((s, t) => s.replace(t, ''), p.textContent), link: p.querySelector('[data-testid="balance-changes-settings"]') }
  }
  const down = () => {
    answer.estimate = async () => {
      throw new Error('offline')
    }
  }
  const cannotRun = () => {
    answer.estimate = async () => ({ simulation: { kind: 'checked', success: true, tried: [] }, host: 'rpc.example', tokens: {}, held: {}, outflows: [] })
  }

  it('where Settings can change the RPC: the way there in words, linked', async () => {
    down()
    let b = await box()
    expect(b.text).toBe('no estimate The RPC endpoint this app uses for Sepolia (rpc.example) didn’t answer, so what this would move isn’t known. Try again, or choose another endpoint under Settings, then Networks.')
    expect(b.link?.getAttribute('href')).toBe('#/settings/networks')
    await act(() => render(null, root as never))
    cannotRun()
    b = await box()
    expect(b.text).toBe('no estimate Your RPC endpoint can’t run it ahead of time: choose another under Settings, then Networks. It could only check that the Safe’s call doesn’t fail now.')
    expect(b.link?.getAttribute('href')).toBe('#/settings/networks')
  })

  it('in the test networks’ build: what happened, with no way to a setting that changes nothing', async () => {
    testNetworksBuild()
    down()
    let b = await box()
    expect(b.text).toBe('no estimate The RPC endpoint this app uses for Sepolia (rpc.example) didn’t answer, so what this would move isn’t known. Try again.')
    expect(b.link).toBeNull()
    await act(() => render(null, root as never))
    cannotRun()
    b = await box()
    expect(b.text).toBe('no estimate Your RPC endpoint can’t run it ahead of time. It could only check that the Safe’s call doesn’t fail now.')
    expect(b.link).toBeNull()
  })
})
