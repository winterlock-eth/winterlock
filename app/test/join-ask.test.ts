// What the join's not-listed panel asks the Safe's signers (src/screens/admin-join.tsx, joinAsk and
// askWords; #136): replacing as the Safe check's way forward says, raising the threshold where the
// check offers it, and adding only where the check shows no way forward. Per case from the check's
// answers written out, then the play page's join states read through the check.

import { IDBFactory } from 'fake-indexeddb'
import { type Address, getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { joinState } from '../src/lib/admin-join'
import { ctxFor } from '../src/lib/chain'
import { chainById } from '../src/lib/chains'
import { getAdminDevice, openDb } from '../src/lib/db'
import { type SafeSigners, type Signer, checkSafeSigners } from '../src/lib/safe-check'
import { STATES } from '../src/play/states'
import { CHAIN, FOURTH_OWNER, NOT_LISTED, OWNER, PROPOSER, TEAMMATE, THIRD_OWNER, network, standIns } from '../src/play/world'
import { type JoinAsk, askWords, joinAsk } from '../src/screens/admin-join'
import { checkWords } from '../src/screens/safe-check'

afterEach(() => vi.unstubAllGlobals())

const at = (n: number): Address => getAddress(`0x${n.toString(16).padStart(40, '0')}`)
const W1 = at(0xa1)
const K1 = at(0xb1)
const K2 = at(0xb2)
const K3 = at(0xb3)
const C1 = at(0xc1)

const winterlock = (address: Address): Signer => ({ address, kind: 'winterlock', quantumSafe: true, toCreate: false })
const key = (address: Address, sent = 1): Signer => ({ address, kind: 'key', quantumSafe: false, signed: { state: 'sent', transactions: sent }, delegated: false, published: false })

/** A check's answer on Sepolia: 2 of the signers given, not protected, unless `p` says otherwise. */
function answer(p: Partial<SafeSigners>): SafeSigners {
  return { chain: 11155111, safe: at(0x5afe), block: 1n, threshold: 2, signers: [], verdict: { kind: 'not-protected' }, wayForward: null, serviceHistory: { state: 'not-needed' }, modules: 0, ...p }
}

/** The line as it reads, the key it names in full. */
const line = (w: ReturnType<typeof askWords>) => [w.before, w.key, w.after].filter(Boolean).join(' ')

const ADD_LINE = 'One of the Safe’s signers adds this address'
const ADD_TIP = 'In their wallet, one of the Safe’s signers adds this address as a signer (in Safe{Wallet}: Settings, then Setup, then Add new signer), and as many signers as the Safe needs sign that.'
const UNPROTECTED = 'Added beside the keys it has, with the threshold as it is, your Winterlock signer protects nothing: they could still sign without it.'

/** The rules the ask keeps: "signer" and "replace", never "owner" or "swap"; no quantum claim of
 * its own; a replace's line never asks to add this address but with the threshold raised. */
function keepsTheRules(a: JoinAsk) {
  for (const safeApp of [true, false]) {
    const w = askWords(a, safeApp)
    for (const s of [line(w), w.tip]) expect(s, s).not.toMatch(/owner|swap|quantum/i)
    if (a.kind === 'replace') expect(line(w).replace('adds it and raises the threshold', '')).not.toMatch(/\badds?\b/i)
  }
}

describe('the ask, from the check’s answer', () => {
  it('not protected, the key the check names: replace it with this address; the tip says how, and why adding alone isn’t enough', () => {
    const r = answer({ signers: [key(K1, 3), key(K2)], wayForward: { replace: { count: 1, candidates: [K1, K2], choice: [K1] }, raiseThreshold: null } })
    const a = joinAsk(r)
    expect(a).toEqual({ kind: 'replace', key: K1, count: 1, keys: true, raise: null })
    // the check's own way forward, above the panel: the same key, marked in its row
    expect(checkWords(r).way?.replace).toMatchObject({ text: 'Replace with a Winterlock signer', marked: [K1] })
    expect(askWords(a, true)).toEqual({
      before: 'One of the Safe’s signers replaces',
      key: K1,
      after: 'with this address',
      tip: `In their wallet, one of the Safe’s signers replaces that key with this address (in Safe{Wallet}: Settings, then Setup), and as many signers as the Safe needs sign that. ${UNPROTECTED}`,
    })
    expect(askWords(a, false).tip).toBe(`In their wallet, one of the Safe’s signers replaces that key with this address, and as many signers as the Safe needs sign that. ${UNPROTECTED}`)
    keepsTheRules(a)
  })

  it('no clear choice: “a key”; where one it may replace isn’t a key, “a signer”', () => {
    const keys = joinAsk(answer({ threshold: 1, signers: [key(K1), key(K2), winterlock(W1)], wayForward: { replace: { count: 1, candidates: [K1, K2], choice: null }, raiseThreshold: null } }))
    expect(keys).toEqual({ kind: 'replace', key: null, count: 1, keys: true, raise: null })
    expect(line(askWords(keys, true))).toBe('One of the Safe’s signers replaces a key with this address')
    const signers = joinAsk(answer({ threshold: 1, signers: [{ address: C1, kind: 'contract', quantumSafe: null }, key(K1), winterlock(W1)], wayForward: { replace: { count: 1, candidates: [K1, C1], choice: null }, raiseThreshold: null } }))
    const w = askWords(signers, true)
    expect(line(w)).toBe('One of the Safe’s signers replaces a signer with this address')
    expect(w.tip).toMatch(/^In their wallet, one of the Safe’s signers replaces that signer with this address .* Added beside the signers it has, with the threshold as it is,/)
    keepsTheRules(keys)
    keepsTheRules(signers)
  })

  it('more than one to replace: their number, as the check gives it, this address one of the Winterlock signers', () => {
    const r = answer({ signers: [key(K1), key(K2), key(K3)], wayForward: { replace: { count: 2, candidates: [K1, K2, K3], choice: null }, raiseThreshold: null } })
    expect(checkWords(r).way?.replace.text).toBe('Replace 2 keys with Winterlock signers')
    const a = joinAsk(r)
    expect(a).toEqual({ kind: 'replace', key: null, count: 2, keys: true, raise: null })
    const w = askWords(a, true)
    expect(line(w)).toBe('One of the Safe’s signers replaces 2 keys with Winterlock signers, one with this address')
    expect(w.tip).toBe(`In their wallet, one of the Safe’s signers replaces those 2 keys with Winterlock signers, one with this address (in Safe{Wallet}: Settings, then Setup), and as many signers as the Safe needs sign that. ${UNPROTECTED}`)
    // two the check names, one of them not a key
    const named = joinAsk(answer({ threshold: 1, signers: [{ address: C1, kind: 'contract', quantumSafe: null }, key(K1), key(K2)], wayForward: { replace: { count: 2, candidates: [K1, K2, C1], choice: null }, raiseThreshold: null } }))
    expect(line(askWords(named, true))).toBe('One of the Safe’s signers replaces 2 signers with Winterlock signers, one with this address')
    keepsTheRules(a)
    keepsTheRules(named)
  })

  it('where the check offers raising the threshold: or adding this address with the threshold at the check’s number, of one signer more', () => {
    const r = answer({ signers: [winterlock(W1), key(K1, 3), key(K2)], wayForward: { replace: { count: 1, candidates: [K1, K2], choice: [K1] }, raiseThreshold: { to: 3 } } })
    expect(checkWords(r).way?.raise?.text).toBe('Or require it: 3 of 3')
    const a = joinAsk(r)
    expect(a).toEqual({ kind: 'replace', key: K1, count: 1, keys: true, raise: { to: 3, of: 4 } })
    const w = askWords(a, true)
    expect(line(w)).toBe(`One of the Safe’s signers replaces ${K1} with this address, or adds it and raises the threshold to 3 of 4`)
    expect(w.tip).toBe(`In their wallet, one of the Safe’s signers replaces that key with this address, or adds it and raises the threshold to 3 of 4 (in Safe{Wallet}: Settings, then Setup), and as many signers as the Safe needs sign that. ${UNPROTECTED}`)
    keepsTheRules(a)
  })

  it('protected, or the check with no way forward (not Safe’s contracts, a module): adding, as before', () => {
    const add = { kind: 'add' }
    expect(joinAsk(answer({ signers: [winterlock(W1), key(K1)], threshold: 2, verdict: { kind: 'protected' } }))).toEqual(add)
    expect(joinAsk(answer({ signers: [key(K1), key(K2)], verdict: { kind: 'cannot-tell', reasons: ['unofficial-safe'] } }))).toEqual(add)
    expect(joinAsk(answer({ signers: [winterlock(W1), key(K1)], verdict: { kind: 'cannot-tell', reasons: ['modules'] }, modules: 1 }))).toEqual(add)
    expect(askWords({ kind: 'add' }, true)).toEqual({ before: ADD_LINE, key: null, after: '', tip: ADD_TIP })
    expect(askWords({ kind: 'add' }, false).tip).toBe('In their wallet, one of the Safe’s signers adds this address as a signer, and as many signers as the Safe needs sign that.')
    keepsTheRules({ kind: 'add' })
  })

  it('can’t tell, with a way forward the check shows all the same: replacing, as the check says', () => {
    const r = answer({
      signers: [{ address: C1, kind: 'contract', quantumSafe: null }, key(K1), winterlock(W1)],
      verdict: { kind: 'cannot-tell', reasons: ['unknown-owners'] },
      wayForward: { replace: { count: 1, candidates: [K1, C1], choice: [K1] }, raiseThreshold: { to: 3 } },
    })
    expect(checkWords(r).way?.replace.text).toBe('Replace with a Winterlock signer')
    expect(joinAsk(r)).toEqual({ kind: 'replace', key: K1, count: 1, keys: true, raise: { to: 3, of: 4 } })
  })
})

describe('the play page’s join states: a Safe that doesn’t list you, read through the check', () => {
  /** The state seeded, the join's state and the check's answer for the Safe its route names. */
  async function read(id: string, safe: Address) {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    const state = STATES.find((s) => s.id === id)!
    expect(state.route).toBe(`/join/${safe}/${CHAIN}`)
    await state.seed!(db, w)
    const dev = (await getAdminDevice(db))!
    const join = await joinState({ db, core: w.core }, dev, await ctxFor(db, CHAIN), safe)
    const r = await checkSafeSigners(CHAIN, safe, { db, you: OWNER })
    return { join: join.kind, r, ask: joinAsk(r), words: askWords(joinAsk(r), !!chainById(CHAIN).safeApp) }
  }

  it('join-replace: 2 of 2 keys, the proposer’s known to have signed; replace it with your signer', async () => {
    const { join, r, ask, words } = await read('join-replace', NOT_LISTED.keys)
    expect(join).toBe('not-listed')
    expect(r.verdict.kind).toBe('not-protected')
    expect(ask).toEqual({ kind: 'replace', key: PROPOSER.address, count: 1, keys: true, raise: null })
    expect(line(words)).toBe(`One of the Safe’s signers replaces ${PROPOSER.address} with this address`)
  })

  it('join-replace-two: 2 of 3 keys; 2 to replace, one with your signer', async () => {
    const { join, r, ask, words } = await read('join-replace-two', NOT_LISTED.threeKeys)
    expect(join).toBe('not-listed')
    expect(r.signers.map((s) => s.address)).toEqual([PROPOSER.address, THIRD_OWNER, FOURTH_OWNER])
    expect(ask).toEqual({ kind: 'replace', key: null, count: 2, keys: true, raise: null })
    expect(line(words)).toBe('One of the Safe’s signers replaces 2 keys with Winterlock signers, one with this address')
  })

  it('join-replace-raise: a teammate’s Winterlock signer and 2 keys, 2 of 3; replace a key, or add yours and raise the threshold to 3 of 4', async () => {
    const { join, r, ask, words } = await read('join-replace-raise', NOT_LISTED.teammate)
    expect(join).toBe('not-listed')
    expect(r.signers.map((s) => [s.address, s.kind, s.quantumSafe])).toEqual([
      [TEAMMATE, 'winterlock', true],
      [THIRD_OWNER, 'key', false],
      [FOURTH_OWNER, 'key', false],
    ])
    expect(checkWords(r, { you: OWNER }).way).toMatchObject({ replace: { text: 'Replace a key with a Winterlock signer', marked: [THIRD_OWNER, FOURTH_OWNER] }, raise: { text: 'Or require it: 3 of 3' } })
    expect(ask).toEqual({ kind: 'replace', key: null, count: 1, keys: true, raise: { to: 3, of: 4 } })
    expect(line(words)).toBe('One of the Safe’s signers replaces a key with this address, or adds it and raises the threshold to 3 of 4')
  })

  it('join-add: 3 of 3 with a teammate’s Winterlock signer, protected; add your signer', async () => {
    const { join, r, ask, words } = await read('join-add', NOT_LISTED.teammateAllSign)
    expect(join).toBe('not-listed')
    expect(r.verdict.kind).toBe('protected')
    expect(ask).toEqual({ kind: 'add' })
    expect(line(words)).toBe(ADD_LINE)
  })

  it('join-add-cant-tell: not of Safe’s official contracts, the check can’t tell and shows no way forward; add your signer', async () => {
    const { join, r, ask, words } = await read('join-add-cant-tell', NOT_LISTED.unofficial)
    expect(join).toBe('not-listed')
    expect(r.verdict).toEqual({ kind: 'cannot-tell', reasons: ['unofficial-safe'] })
    expect(r.wayForward).toBeNull()
    expect(ask).toEqual({ kind: 'add' })
    expect(line(words)).toBe(ADD_LINE)
  })
})
