// The flat wallet's team Safes in our screens (screens/wallet-team.tsx): each signer's kind a label
// (never a check), the Safes found on the wallet's network, and Adding a Safe and a Safe's signers
// reached through the router with the wallet's port. The Anvil runs are flat-team.test.ts (the
// wallet's read on a local chain) and flat-join.test.ts (through the relayer on a copy of Sepolia).

import { type VNode, h } from 'preact'
import { getAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import { CHAINS } from '../src/lib/chains'
import type { ChainResult } from '../src/lib/find-safes'
import type { SafeSigners } from '../src/lib/safe-check'
import { JoinPage } from '../src/screens/join'
import { type Routes, route } from '../src/screens/router'
import { TEXTS, checkWords } from '../src/screens/safe-check'
import { WalletOwners, foundSafes, kindsOf, walletJoin } from '../src/screens/wallet-team'

const CHAIN = 11155111
const OWNER = getAddress('0x0000000000000000000000000000000000000a11')
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TEAM = getAddress('0x5afe00000000000000000000000000000000beef')
const KEY = getAddress('0x00000000000000000000000000000000000000c0')
const wallet = { owner: OWNER, safe: SAFE }

describe('each signer’s kind', () => {
  it('is the read’s class by lower-case address, the wallet’s own signer marked only where given', () => {
    const owners = [{ address: OWNER, kind: 'winterlock' as const }, { address: KEY, kind: 'key' as const }]
    expect(kindsOf(owners)).toEqual({ [OWNER.toLowerCase()]: { kind: 'winterlock' }, [KEY.toLowerCase()]: { kind: 'key' } })
    expect(kindsOf(owners, OWNER)[OWNER.toLowerCase()]).toEqual({ kind: 'winterlock', yours: true })
  })

  it('names a contract the check can’t tell a Winterlock signer where the wallet recognises it, and counts nothing more', () => {
    const r = { chain: CHAIN, safe: TEAM, block: 1n, threshold: 2, modules: 0, wayForward: null, serviceHistory: { state: 'not-needed' },
      verdict: { kind: 'cannot-tell', reasons: ['unknown-owners'] },
      signers: [{ address: OWNER, kind: 'contract', quantumSafe: null }, { address: KEY, kind: 'contract', quantumSafe: null }] } as SafeSigners
    const kinds = { [OWNER.toLowerCase()]: { kind: 'winterlock' as const } }
    const [own, other] = checkWords(r, { kinds }).signers
    expect([own.line, own.state]).toEqual([TEXTS.winterlock, 'unknown'])
    expect(other.line).toEqual(TEXTS.contract)
    expect(checkWords(r, { kinds }).verdict).toEqual(checkWords(r).verdict)
  })
})

describe('the Safes found on the wallet’s network', () => {
  it('those that list its signer now, each once, never its own', () => {
    const chain = CHAINS.find((c) => c.id === CHAIN)!
    const f = (safe: typeof SAFE, listed = true, solo = false) => ({ safe, how: ['relayer' as const], listed, have: false, solo, owners: [OWNER, KEY], threshold: 2 })
    const results: ChainResult[] = [
      { chain, found: [f(SAFE, true, true), f(TEAM)] },
      { chain, found: [f(TEAM), f(KEY, false)] },
      { chain, found: [], error: 'The relayer is busy: try again later.' },
    ]
    expect(foundSafes(results, wallet)).toEqual([{ chain: CHAIN, safe: TEAM, chains: [CHAIN], threshold: 2, signers: 2 }])
  })

  it('reads and grants on the wallet’s network only', async () => {
    const port = walletJoin(wallet, CHAIN)
    expect([port.chain, port.found, port.scanned]).toEqual([CHAIN, undefined, undefined])
    await expect(port.read!({} as never, 84532, TEAM)).rejects.toThrow('works on Sepolia only')
    await expect(port.grant!({} as never, 84532, TEAM, () => {})).rejects.toThrow('works on Sepolia only')
  })
})

describe('through the router', () => {
  const routes: Routes = {
    full: false, send: () => null, activity: () => null, token: () => null,
    owners: (chain, safe) => h(WalletOwners, { chain, safe, wallet }) as VNode,
    join: walletJoin(wallet, CHAIN),
  }
  const device = { owner: OWNER } as never

  it('Add a Safe and its steps open on the wallet’s port', () => {
    for (const path of ['/join', `/join/${CHAIN}/${TEAM}`, `/join/${CHAIN}/${TEAM}/key`]) {
      const s = route(path, device, routes) as VNode<Record<string, unknown>>
      expect([s.type, s.props.port, s.props.owner], path).toEqual([JoinPage, routes.join, OWNER])
    }
  })

  it('a Safe’s signers, read-only with each one’s kind', () => {
    const s = route(`/safe/${CHAIN}/${TEAM}/owners`, device, routes) as VNode<Record<string, unknown>>
    expect([s.type, s.props.chain, s.props.safe, s.props.wallet]).toEqual([WalletOwners, CHAIN, TEAM, wallet])
  })
})
