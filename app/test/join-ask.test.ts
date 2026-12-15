// What the join's not-listed panel asks the Safe's signers (src/screens/admin-join.tsx, joinAsk and
// askWords; #136): replacing as the Safe check's way forward says, raising the threshold where the
// check offers it, and adding only where the check shows no way forward; no ask while the check
// reads or once it has failed (askState, SignersAsk; #153). Per case from the check's answers
// written out, then the play page's join states read through the check. And the Check button's
// class (SafeField; #116).

import { IDBFactory } from 'fake-indexeddb'
import { type Address, getAddress, hexToBigInt, isAddressEqual } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { hasVerifiedQuorum } from '../src/lib/signing-quorum'
import { joinState } from '../src/lib/admin-join'
import { ctxFor } from '../src/lib/chain'
import { chainById } from '../src/lib/chains'
import { getAdminDevice, openDb } from '../src/lib/db'
import { SafeCheckError, type SafeSigners, type Signer, checkSafeSigners } from '../src/lib/safe-check'
import { STATES } from '../src/play/states'
import { CHAIN, FOURTH_OWNER, NOT_LISTED, OWNER, PROPOSER, TEAMMATE, THIRD_OWNER, network, standIns } from '../src/play/world'
import { type AskState, type JoinAsk, SafeField, SignersAsk, askState, askWords, joinAsk } from '../src/screens/admin-join'
import { checkWords, failureWords } from '../src/screens/safe-check'

afterEach(() => vi.unstubAllGlobals())

const at = (n: number): Address => getAddress(`0x${n.toString(16).padStart(40, '0')}`)
const W1 = at(0xa1)
const K1 = at(0xb1)
const K2 = at(0xb2)
const K3 = at(0xb3)
const C1 = at(0xc1)

const winterlock = (address: Address): Signer => ({ address, kind: 'hash-based', quantumSafe: true })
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
    expect(checkWords(r).way?.replace).toMatchObject({ text: 'Replace with a hash-based signer', marked: [K1] })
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
    expect(checkWords(r).way?.replace.text).toBe('Replace 2 keys with hash-based signers')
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
    expect(checkWords(r).way?.raise?.text).toBe('Or require the hash-based signer: 3 of 3')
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
    expect(checkWords(r).way?.replace.text).toBe('Replace with a hash-based signer')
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
      [TEAMMATE, 'hash-based', true],
      [THIRD_OWNER, 'key', false],
      [FOURTH_OWNER, 'key', false],
    ])
    expect(checkWords(r, { you: OWNER }).way).toMatchObject({ replace: { text: 'Replace a key with a hash-based signer', marked: [THIRD_OWNER, FOURTH_OWNER] }, raise: { text: 'Or require the hash-based signer: 3 of 3' } })
    expect(ask).toEqual({ kind: 'replace', key: null, count: 1, keys: true, raise: { to: 3, of: 4 } })
    expect(line(words)).toBe('One of the Safe’s signers replaces a key with this address, or adds it and raises the threshold to 3 of 4')
  })

  it('join-quorum: a checked hash-based pair can act without the third signer', async () => {
    const { r } = await read('join-quorum', NOT_LISTED.quorum)
    expect(hasVerifiedQuorum(r)).toBe(true)
  })

  it('join-add: 3 of 3 with a teammate’s Winterlock signer, protected; add your signer', async () => {
    const { join, r, ask, words } = await read('join-add', NOT_LISTED.teammateAllSign)
    expect(join).toBe('not-listed')
    expect(r.verdict.kind).toBe('protected')
    expect(hasVerifiedQuorum(r)).toBe(false)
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

/** A component's tree with every function component called; its elements by test id or class; its
 * text. Nothing here renders preact. */
type Node = { type: unknown; props: Record<string, unknown> & { children?: unknown; class?: string } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (Array.isArray(n) ? n : isNode(n) ? [n.props.children].flat() : []).filter((c) => c !== undefined && c !== null && c !== false)
const all = (n: unknown, pick: (x: Node) => boolean): Node[] => [...(isNode(n) && pick(n) ? [n] : []), ...kids(n).flatMap((x) => all(x, pick))]
const byTestId = (n: unknown, id: string) => all(n, (x) => x.props['data-testid'] === id)
const byClass = (n: unknown, c: string) => all(n, (x) => String(x.props.class ?? '').split(' ').includes(c))
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : kids(n).map(text).join(''))

describe('the panel while the check reads, and once it has failed: no ask to add or replace (#153)', () => {
  const READING = 'Checking the Safe’s signers…'
  const FAILED = 'What to ask the Safe’s signers couldn’t be worked out: its signers couldn’t be checked.'
  const COMPARE = 'Compare the first and last 8 characters with the ones you wrote down.'
  const panel = (ask: AskState) => expand(SignersAsk({ ask, safeApp: true }))

  it('askState: reading and failed stay as they are, never adding in their place; a result gives its ask', () => {
    expect(askState({ kind: 'reading' })).toEqual({ kind: 'reading' })
    expect(askState({ kind: 'failed', retry: true })).toEqual({ kind: 'failed', retry: true })
    expect(askState({ kind: 'failed', retry: false })).toEqual({ kind: 'failed', retry: false })
    const r = answer({ signers: [key(K1, 3), key(K2)], wayForward: { replace: { count: 1, candidates: [K1, K2], choice: [K1] }, raiseThreshold: null } })
    expect(askState({ kind: 'read', result: r })).toEqual(joinAsk(r))
    expect(askState({ kind: 'read', result: answer({ signers: [winterlock(W1), key(K1)], verdict: { kind: 'protected' } }) })).toEqual({ kind: 'add' })
  })

  it('reading: “Checking the Safe’s signers…” as a pending state mark, then the line to compare the address', () => {
    const tree = panel({ kind: 'reading' })
    const [ask] = byTestId(tree, 'join-ask-signers')
    expect(ask.props['data-ask']).toBe('reading')
    expect(text(ask)).toBe(READING)
    const [mark] = byClass(ask, 'state-mark')
    expect(mark.props.class).toBe('state-mark state-mark--pending')
    expect(byClass(mark, 'state-mark__glyph')).toHaveLength(1)
    expect(text(tree)).toBe(`${READING}${COMPARE}`)
    expect(text(tree)).not.toMatch(/\badds?\b|replaces?|owner|swap/i)
    // no tip to open: nothing asked yet
    expect(byClass(tree, 'term')).toHaveLength(0)
  })

  it('failed: the ask couldn’t be worked out, and “Check again above” where the check shows it', () => {
    const again = panel({ kind: 'failed', retry: true })
    const [ask] = byTestId(again, 'join-ask-signers')
    expect(ask.props['data-ask']).toBe('failed')
    expect(text(ask)).toBe(`${FAILED} Check again above.`)
    expect(text(byTestId(panel({ kind: 'failed', retry: false }), 'join-ask-signers')[0])).toBe(FAILED)
    for (const tree of [again, panel({ kind: 'failed', retry: false })]) {
      expect(text(tree)).not.toMatch(/\badds?\b|replaces?|owner|swap/i)
      expect(text(tree)).toContain(COMPARE)
      expect(byClass(tree, 'term')).toHaveLength(0)
    }
  })

  it('the words where the check gives no answer, by its failure: “Check again above” only where it can answer again', () => {
    expect(failureWords(new SafeCheckError('rpc', 'unreachable'), CHAIN).retry).toBe(true)
    expect(failureWords(new Error('?'), CHAIN).retry).toBe(true)
    for (const code of ['unsupported-network', 'no-contract', 'not-a-safe', 'wrong-chain'] as const) expect(failureWords(new SafeCheckError(code), CHAIN).retry).toBe(false)
  })
})

describe('the Check button beside the Safe’s address (#116)', () => {
  const button = (named: boolean) => {
    const [b] = byTestId(expand(SafeField({ label: 'The Safe’s address on Sepolia', draft: '', onDraft: () => {}, named, onCheck: () => {} })), 'join-check')
    return b
  }

  it('before a Safe is named, the screen’s primary action, never the browser’s own button; once one is, secondary', () => {
    expect(button(false).props.class).toBe('btn btn--primary')
    expect(button(true).props.class).toBe('btn btn--secondary')
    expect(text(button(false))).toBe('Check')
  })
})

describe('the play page’s join states while the check has no answer (#153)', () => {
  /** The state seeded, and the join's state of the Safe its route names. */
  async function seeded(id: string) {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    const state = STATES.find((s) => s.id === id)!
    expect(state.route).toBe(`/join/${NOT_LISTED.keys}/${CHAIN}`)
    await state.seed!(db, w)
    const dev = (await getAdminDevice(db))!
    const join = await joinState({ db, core: w.core }, dev, await ctxFor(db, CHAIN), NOT_LISTED.keys)
    return { w, db, join: join.kind }
  }
  const outcome = (p: Promise<SafeSigners>) => p.then(() => 'read', () => 'failed')

  it('join-reading: the Safe doesn’t list you, and the check is still reading its signers once another Safe’s check has read', async () => {
    const { w, db, join } = await seeded('join-reading')
    expect(join).toBe('not-listed')
    let stalled = 'reading'
    outcome(checkSafeSigners(CHAIN, NOT_LISTED.keys, { db, you: OWNER })).then((o) => (stalled = o))
    expect(await outcome(checkSafeSigners(CHAIN, NOT_LISTED.threeKeys, { db, you: OWNER }))).toBe('read')
    expect(stalled).toBe('reading')
    // the read it waits on: the Safe's singleton, which the join's own reads didn't ask
    expect(w.chain.asked.some((a) => a.method === 'eth_getStorageAt' && isAddressEqual(a.params[0], NOT_LISTED.keys) && hexToBigInt(a.params[1]) === 0n)).toBe(true)
  })

  it('join-check-failed: the Safe doesn’t list you, and the check fails as the RPC refuses a read; Check again may answer', async () => {
    const { db, join } = await seeded('join-check-failed')
    expect(join).toBe('not-listed')
    const e = await checkSafeSigners(CHAIN, NOT_LISTED.keys, { db, you: OWNER }).then(
      () => null,
      (x: unknown) => x,
    )
    expect(e).toBeInstanceOf(SafeCheckError)
    expect((e as SafeCheckError).code).toBe('rpc')
    expect(askState({ kind: 'failed', retry: failureWords(e, CHAIN).retry })).toEqual({ kind: 'failed', retry: true })
  })
})
