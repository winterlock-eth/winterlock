// Send's warning for a recipient that is a contract on another of the build's networks but has no
// code on the one sent on (#201; lib/recipients.ts, contractElsewhere; screens/recipients.tsx,
// ContractElsewhere): a Safe on Ethereum never created on Arbitrum One, where what is sent to its
// address stays. The code is read on the network sent on and, only where there is none, on each
// other main network, in parallel, once per network and address while the app runs. A delegation
// (EIP-7702) is an ordinary account's; a read that fails names nothing and is made again. The
// networks are the play page's stand-ins of a build of mainnets (lib/chain.ts, NETWORKS_STAND_IN),
// each a chain stand-in whose requests are counted; and the play page's state of the warning.

import type { VNode } from 'preact'
import { type Address, type Hex, getAddress, keccak256, toBytes } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { NETWORKS_STAND_IN } from '../src/lib/account-networks'
import { contractElsewhere, forgetCodes } from '../src/lib/recipients'
import { ContractElsewhere, TEXTS } from '../src/screens/recipients'
import { IDBFactory } from 'fake-indexeddb'
import { openDb } from '../src/lib/db'
import { STATES } from '../src/play/states'
import { CHAIN, SAFE as TEAM_SAFE, WALLET, network, standIns } from '../src/play/world'
import { ChainStandIn } from './chain-stand-in'
import { freshDb } from './helpers'

const addr = (s: string): Address => getAddress(`0x${keccak256(toBytes(`send elsewhere test: ${s}`)).slice(26)}`)
const [SAFE, KEY, DELEGATED, BOTH] = [addr('a Safe on Ethereum'), addr('an ordinary account'), addr('a delegated account'), addr('a Safe on Ethereum and Base')]
const CONTRACT = '0x6080604052' as Hex
const DELEGATION = `0xef0100${'11'.repeat(20)}` as Hex
const ETH = 11155111
const ARB = 42161
const BASE = 8453

/** A build of mainnets stood in, as the play page's (states.ts, asMainnets): Sepolia read as
 * Ethereum, Arbitrum One's and Base's stand-ins as themselves. */
function mainnets() {
  const nets = { eth: new ChainStandIn({ chainId: ETH }), arb: new ChainStandIn({ chainId: ARB }), base: new ChainStandIn({ chainId: BASE }) }
  NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: ETH, as: 1, ctx: async () => nets.eth.ctx() }, { chain: ARB, as: ARB, ctx: async () => nets.arb.ctx() }, { chain: BASE, as: BASE, ctx: async () => nets.base.ctx() })
  /** The eth_getCode requests each network had, by its stand-in. */
  const reads = () => Object.fromEntries(Object.entries(nets).map(([k, n]) => [k, n.asked.filter((a) => a.method === 'eth_getCode').length]))
  return { ...nets, reads }
}

/** The words of a preact element and its children, as it renders them. */
const words = (n: unknown): string =>
  typeof n === 'string' ? n : Array.isArray(n) ? n.map(words).join('') : n && typeof n === 'object' && 'props' in n ? words((n as { props: { children?: unknown } }).props.children) : ''

beforeEach(() => forgetCodes())
afterEach(() => {
  NETWORKS_STAND_IN.length = 0
  vi.unstubAllGlobals()
})

describe('a recipient that is a contract on another network but has no code on the one sent on (#201)', () => {
  it('is warned of, naming where it is a contract; one read on the network sent on, then one on each other network', async () => {
    const n = mainnets()
    n.eth.setCode(SAFE, CONTRACT)
    const { db } = await freshDb()
    expect(await contractElsewhere(db, ARB, SAFE)).toEqual([ETH])
    expect(n.reads()).toEqual({ eth: 1, base: 1, arb: 1 })
    // kept per network and address while the app runs: asked again, nothing is read
    expect(await contractElsewhere(db, ARB, SAFE)).toEqual([ETH])
    expect(await contractElsewhere(db, BASE, SAFE)).toEqual([ETH])
    expect(n.reads()).toEqual({ eth: 1, base: 1, arb: 1 })
    // on Ethereum, where it is a contract: none of the others read
    expect(await contractElsewhere(db, ETH, SAFE)).toEqual([])
    expect(n.reads()).toEqual({ eth: 1, base: 1, arb: 1 })
    // a contract on two networks: both named, in the build's order
    n.eth.setCode(BOTH, CONTRACT)
    n.base.setCode(BOTH, CONTRACT)
    expect(await contractElsewhere(db, ARB, BOTH)).toEqual([ETH, BASE])
    expect(n.reads()).toEqual({ eth: 2, base: 2, arb: 2 })
  })

  it('isn’t warned of where it is an ordinary account on every network, or an EIP-7702 delegation’s', async () => {
    const n = mainnets()
    n.eth.setCode(DELEGATED, DELEGATION)
    n.base.setCode(DELEGATED, DELEGATION)
    const { db } = await freshDb()
    expect(await contractElsewhere(db, ARB, KEY)).toEqual([])
    expect(await contractElsewhere(db, ARB, DELEGATED)).toEqual([])
    expect(n.reads()).toEqual({ eth: 2, base: 2, arb: 2 })
  })

  it('reads no other network where it has code on the one sent on, a delegation’s included', async () => {
    const n = mainnets()
    n.arb.setCode(SAFE, CONTRACT)
    n.eth.setCode(SAFE, CONTRACT)
    n.arb.setCode(DELEGATED, DELEGATION)
    const { db } = await freshDb()
    expect(await contractElsewhere(db, ARB, SAFE)).toEqual([])
    expect(await contractElsewhere(db, ARB, DELEGATED)).toEqual([])
    expect(n.reads()).toEqual({ eth: 0, base: 0, arb: 2 })
  })

  it('shows nothing for a read that fails, never a pass, and reads it again next time', async () => {
    const n = mainnets()
    n.eth.setCode(SAFE, CONTRACT)
    const { db } = await freshDb()
    // Ethereum's read fails: it isn't named, and nothing else is
    const ethDown = n.eth.fail('eth_getCode')
    expect(await contractElsewhere(db, ARB, SAFE)).toEqual([])
    ethDown()
    // read again, Ethereum's alone: the others are kept
    expect(await contractElsewhere(db, ARB, SAFE)).toEqual([ETH])
    expect(n.reads()).toEqual({ eth: 2, base: 1, arb: 1 })
    // the read on the network sent on fails: nothing, and no other network is read
    const baseDown = n.base.fail('eth_getCode')
    expect(await contractElsewhere(db, BASE, KEY)).toEqual([])
    expect(n.reads()).toEqual({ eth: 2, base: 2, arb: 1 })
    baseDown()
    // the endpoint itself can't be had
    NETWORKS_STAND_IN[0].ctx = () => Promise.reject(new Error('refused'))
    expect(await contractElsewhere(db, ARB, BOTH)).toEqual([])
    expect(n.reads()).toEqual({ eth: 2, base: 3, arb: 2 })
  })

  it('reads nothing in a build of test networks: no main network to compare', async () => {
    const sepolia = new ChainStandIn({ chainId: ETH })
    const baseSepolia = new ChainStandIn({ chainId: 84532 })
    sepolia.setCode(SAFE, CONTRACT)
    NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: ETH, as: ETH, ctx: async () => sepolia.ctx() }, { chain: 84532, as: 84532, ctx: async () => baseSepolia.ctx() })
    expect(await contractElsewhere((await freshDb()).db, 84532, SAFE)).toEqual([])
    expect([...sepolia.asked, ...baseSepolia.asked]).toEqual([])
  })
})

describe('the warning’s words, on the form and the review', () => {
  it('name where it is a contract and the network sent on, by the names the screens show them by', () => {
    mainnets()
    const form = ContractElsewhere({ chain: ARB, on: [ETH], testid: 'to-elsewhere' }) as VNode<{ class: string; 'data-testid': string; 'data-on': string }>
    expect(words(form)).toBe('A contract on Ethereum, but not on Arbitrum One. Funds sent may be lost.')
    expect([form.props.class, form.props['data-testid'], form.props['data-on']]).toEqual(['error t-small', 'to-elsewhere', String(ETH)])
    // the review's, the same words under the same address
    const review = ContractElsewhere({ chain: ARB, on: [ETH], testid: 'review-elsewhere' }) as VNode<{ 'data-testid': string }>
    expect([words(review), review.props['data-testid']]).toEqual([words(form), 'review-elsewhere'])
    expect(words(ContractElsewhere({ chain: ARB, on: [ETH, BASE], testid: 'to-elsewhere' }))).toBe('A contract on Ethereum and Base, but not on Arbitrum One. Funds sent may be lost.')
    expect(TEXTS.elsewhere('Arbitrum One', 'Base')).toBe('A contract on Arbitrum One, but not on Base. Funds sent may be lost.')
    // nothing to warn of: nothing at all, never a line that says the address is clear
    expect(ContractElsewhere({ chain: ARB, on: [], testid: 'to-elsewhere' })).toBeNull()
  })
})

describe('play state: send-contract-elsewhere', () => {
  it('Send on Arbitrum One with the team Safe’s address, a Safe on Ethereum alone: warned of, naming Ethereum', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    const state = STATES.find((s) => s.id === 'send-contract-elsewhere')!
    expect(state.route).toBe(`/safe/${ARB}/${WALLET}/send/pick/native/home/${CHAIN}`)
    expect(state.then).toBeTypeOf('function')
    await state.seed!(db, w)
    expect(await contractElsewhere(db, ARB, TEAM_SAFE)).toEqual([CHAIN])
    expect(words(ContractElsewhere({ chain: ARB, on: [CHAIN], testid: 'to-elsewhere' }))).toBe('A contract on Ethereum, but not on Arbitrum One. Funds sent may be lost.')
  })
})
