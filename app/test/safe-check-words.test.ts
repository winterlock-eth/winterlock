// The Safe check's words (src/screens/safe-check.tsx): each signer's short line and tip, the
// verdict and its tip, the way forward and the failures, per case. The view models are written out
// here, as lib/safe-check.ts answers them; the play page's team Safe is read through the check.

import { IDBFactory } from 'fake-indexeddb'
import { type Address, getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { getSafeAccount, openDb } from '../src/lib/db'
import { type SafeSigners, SafeCheckError, type Signer, checkSafeSigners } from '../src/lib/safe-check'
import { SAFE_141 } from '../src/lib/solo'
import { STATES } from '../src/play/states'
import { CHAIN, OWNER, PROPOSER, SAFE as TEAM, THIRD_OWNER, network, settings, standIns } from '../src/play/world'
import { type CheckWords, TEXTS, checkWords, failureWords } from '../src/screens/safe-check'

afterEach(() => vi.unstubAllGlobals())

const at = (n: number): Address => getAddress(`0x${n.toString(16).padStart(40, '0')}`)
const W1 = at(0xa1)
const W2 = at(0xa2)
const K1 = at(0xb1)
const K2 = at(0xb2)
const K3 = at(0xb3)

const standard = (address: Address): Signer => ({ address, kind: 'hash-based', quantumSafe: true })
const key = (address: Address, signed: Extract<Signer, { kind: 'key' }>['signed'], extra: { delegated?: boolean; published?: boolean } = {}): Signer => ({
  address,
  kind: 'key',
  quantumSafe: false,
  signed,
  delegated: !!extra.delegated,
  published: !!extra.published,
})
const sent = (n: number) => ({ state: 'sent', transactions: n }) as const
const notKnown = { state: 'not-known' } as const
const notRead = { state: 'not-read' } as const

/** A check's answer on Sepolia: 2 of the signers given, not protected, unless `p` says otherwise. */
function answer(p: Partial<SafeSigners>): SafeSigners {
  return { chain: 11155111, safe: at(0x5afe), block: 1n, threshold: 2, signers: [], verdict: { kind: 'not-protected' }, wayForward: null, serviceHistory: { state: 'not-needed' }, modules: 0, ...p }
}

/** Every sentence the words hold, for the rules that hold for all of them. */
function sentences(w: CheckWords): string[] {
  return [w.needs, ...w.signers.flatMap((s) => [s.line.text, s.line.tip ?? '']), w.verdict.title, w.verdict.tip, w.way?.replace.text ?? '', w.way?.raise?.text ?? '', w.warning ?? ''].filter(Boolean)
}

/** The rules every answer keeps: no "never signed" but in its own denial, no "swap", no adding as
 * the way forward, no claim stronger than "designed to resist quantum computers". */
function keepsTheRules(w: CheckWords) {
  for (const s of sentences(w)) {
    expect(s.replace('“Not seen” isn’t “never signed”', ''), s).not.toMatch(/never signed/i)
    expect(s, s).not.toMatch(/swap|quantum-proof|quantum-safe|immune|unbreakable/i)
    if (/quantum computers/.test(s)) expect(s, s).toMatch(/designed to resist quantum computers/)
  }
  if (w.way) expect(`${w.way.replace.text} ${w.way.raise?.text ?? ''}`).not.toMatch(/\badd/i)
}

describe('the play page’s team Safe', () => {
  it('2 of 3: you, the proposer who has signed, the third owner with no signature seen; not protected; the unclassified signer cannot establish protection', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await settings(db, w)
    const r = await checkSafeSigners(CHAIN, TEAM, { db })
    const words = checkWords(r, { you: OWNER })
    expect(words.needs).toBe('signers must sign')
    expect(words.signers.map((s) => [s.you, s.state, s.line.text, s.toReplace])).toEqual([
      [true, 'unknown', 'Contract · can’t tell', false],
      [false, 'danger', 'Key · has signed', true],
      [false, 'pending', 'No signature seen', true],
    ])
    expect(words.signers[1].line.tip).toBe('It has sent 4 transactions on Sepolia, so its public key is known.')
    expect(words.signers[2].line.tip).toBe(
      'No code on Sepolia: an ordinary key, or a Winterlock signer not created here yet. No transaction by it on Sepolia, and no signature at Safe’s Transaction Service for this Safe. “Not seen” isn’t “never signed”: it may have signed on another network, for another Safe, or off chain, as a sign-in or a permit, which leaves no trace.',
    )
    expect(words.verdict).toEqual({
      kind: 'not-protected',
      title: 'Not protected yet',
      tip: '2 of its signers can sign without a hash-based signer. Their signatures rest on elliptic curves: whoever could work out a private key from its public key could sign with it, and a key’s public key is known once it has signed. Replacing the 2 keys marked “To replace” with verified hash-based signers means one must sign; adding one alone doesn’t.',
    })
    // the button no longer holds the address: its row is marked
    expect(words.way?.replace).toMatchObject({ text: 'Replace 2 keys with hash-based signers', key: null, first: PROPOSER.address, among: [PROPOSER.address, THIRD_OWNER, OWNER], marked: [PROPOSER.address, THIRD_OWNER] })
    expect(words.way?.replace.text).not.toMatch(/0x/)
    expect(words.way?.raise).toBeNull()
    expect(words.warning).toBeNull()
    keepsTheRules(words)
  })

  it('the safe-check state: the team Safe and the sample owner are public addresses', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    const state = STATES.find((s) => s.id === 'safe-check')!
    expect(state.route).toBe(`/safe/${CHAIN}/${TEAM}/check`)
    await state.seed!(db, w)
    expect((await getSafeAccount(db))?.owner).toBe(OWNER)
  })
})

describe('the verdict', () => {
  it('protected: whichever 2 sign, a hash-based signer is among them; no way forward', () => {
    const w = checkWords(answer({ signers: [standard(W1), key(K1, sent(5)), standard(W2)], verdict: { kind: 'protected' } }), { you: W1 })
    expect(w.verdict.title).toBe('A hash-based signer must sign')
    expect(w.verdict.tip).toBe('Whichever 2 of its 3 signers sign, at least one is a hash-based signer, designed to resist quantum computers. The check covers who can sign for this Safe, nothing more.')
    expect(w.signers.map((s) => s.you)).toEqual([true, false, false])
    expect(w.way).toBeNull()
    expect(w.signers.some((s) => s.toReplace)).toBe(false)
    keepsTheRules(w)
  })

  it('protected, all must sign, and one signer alone; a hash-based signer of another make', () => {
    expect(checkWords(answer({ threshold: 3, signers: [key(K1, sent(1)), key(K2, sent(1)), standard(W1)], verdict: { kind: 'protected' } })).verdict.tip).toMatch(/^All 3 of its signers must sign, and at least one is a hash-based signer, designed to resist quantum computers\./)
    const one = checkWords(answer({ threshold: 1, signers: [standard(W1)], verdict: { kind: 'protected' } }))
    expect(one.needs).toBe('signer must sign')
    expect(one.verdict.tip).toMatch(/^Its one signer is a hash-based signer, designed to resist quantum computers\./)
    const other = checkWords(answer({ threshold: 1, signers: [{ address: W1, kind: 'hash-based', quantumSafe: true }], verdict: { kind: 'protected' } }))
    expect(other.verdict.title).toBe('A hash-based signer must sign')
    expect(other.signers[0].line.text).toBe('Hash-based signer')
  })

  it('not protected, 1 of 1, an ordinary key: replacing it is the only way', () => {
    const w = checkWords(answer({ threshold: 1, signers: [key(K1, notKnown)], serviceHistory: { state: 'read', complete: true }, wayForward: { replace: { count: 1, candidates: [K1], choice: [K1] }, raiseThreshold: null } }))
    expect(w.verdict.tip).toMatch(/^Its one signer isn’t designed to resist quantum computers\. Its signatures rest on an elliptic curve:/)
    expect(w.way).toEqual({ replace: { text: 'Replace with a hash-based signer', key: K1, keys: true, first: K1, among: [K1], marked: [K1] }, raise: null })
    expect(w.signers[0].toReplace).toBe(true)
    keepsTheRules(w)
  })

  it('not protected, no clear choice: a key, unnamed; two to replace: their number', () => {
    const both = checkWords(answer({ signers: [key(K1, sent(2)), key(K2, sent(1)), standard(W1)], wayForward: { replace: { count: 1, candidates: [K1, K2], choice: null }, raiseThreshold: { to: 3 } } }))
    expect(both.way?.replace).toMatchObject({ text: 'Replace a key with a hash-based signer', key: null, keys: true, first: K1, among: [K1, K2], marked: [K1, K2] })
    // either key could be the one: both are marked, the Winterlock signer isn't
    expect(both.signers.map((s) => s.toReplace)).toEqual([true, true, false])
    const two = checkWords(
      answer({ threshold: 2, signers: [key(K1, sent(2)), key(K2, sent(1)), key(K3, sent(1))], wayForward: { replace: { count: 2, candidates: [K1, K2, K3], choice: null }, raiseThreshold: null } }),
    )
    expect(two.verdict.tip).toMatch(/^None of its 3 signers is designed to resist quantum computers\./)
    expect(two.way?.replace.text).toBe('Replace 2 keys with hash-based signers')
    expect(two.signers.map((s) => s.toReplace)).toEqual([true, true, true])
    // a signer it can't classify might be quantum-safe: not "none of its signers"
    const unread = checkWords(answer({ signers: [key(K1, sent(2)), key(K2, sent(1)), { address: K3, kind: 'unknown', quantumSafe: null }] }))
    expect(unread.verdict.tip).toMatch(/^2 of its signers can sign without a hash-based signer\. Their signatures rest on elliptic curves:/)
    keepsTheRules(both)
    keepsTheRules(two)
  })

  it('a module: never protected; it says a module can act without the signers', () => {
    const alone = checkWords(answer({ signers: [standard(W1), key(K1, sent(1)), standard(W2)], verdict: { kind: 'cannot-tell', reasons: ['modules'] }, modules: 1 }))
    expect(alone.verdict).toEqual({ kind: 'cannot-tell', title: 'A module can act without the signers', tip: 'The check doesn’t judge what a module can do, so it can’t call this Safe protected.' })
    expect(alone.warning).toBeNull()
    expect(checkWords(answer({ verdict: { kind: 'cannot-tell', reasons: ['modules'] }, modules: 2 })).verdict.title).toBe('2 modules can act without the signers')
    // not protected, with a module: the way forward alone doesn't make it protected, and a note says so
    const too = checkWords(
      answer({ signers: [standard(W1), key(K1, sent(1)), key(K2, sent(1))], modules: 1, wayForward: { replace: { count: 1, candidates: [K1, K2], choice: null }, raiseThreshold: { to: 3 } } }),
    )
    expect(too.verdict.title).toBe('Not protected yet')
    expect(too.warning).toBe('A module can also act without the signers.')
    for (const w of [alone, too]) for (const s of sentences(w)) expect(s).not.toMatch(/^Protected|is protected/)
  })

  it('can’t tell: a signer it can’t classify, a contract not Safe’s own, a threshold of 0', () => {
    const c = at(0xc1)
    const unknown = checkWords(
      answer({ signers: [{ address: c, kind: 'contract', quantumSafe: null }, key(K1, sent(1)), standard(W1)], verdict: { kind: 'cannot-tell', reasons: ['unknown-owners'] }, wayForward: { replace: { count: 1, candidates: [K1, c], choice: [K1] }, raiseThreshold: { to: 3 } } }),
    )
    expect(unknown.verdict).toEqual({ kind: 'cannot-tell', title: 'Can’t tell', tip: 'The check can’t tell how one of its signers signs, and that could make the difference. Replacing the key marked “To replace” with a verified hash-based signer means one must sign; adding one alone doesn’t.' })
    expect(unknown.signers[0]).toMatchObject({ state: 'unknown', line: TEXTS.contract })
    expect(unknown.way?.replace.text).toBe('Replace with a hash-based signer')
    // the key the check names is marked; the contract it can't tell isn't
    expect(unknown.signers.map((s) => s.toReplace)).toEqual([false, true, false])
    expect(checkWords(answer({ verdict: { kind: 'cannot-tell', reasons: ['unofficial-safe'] } })).verdict.title).toBe('Not made of Safe’s official contracts')
    const zero = checkWords(answer({ threshold: 0, verdict: { kind: 'cannot-tell', reasons: ['no-threshold', 'modules'] }, modules: 1 }))
    expect(zero.verdict).toMatchObject({ title: 'This Safe was never set up', tip: 'Its threshold is 0.' })
    expect(zero.warning).toBe('A module can also act without the signers.')
  })
})

describe('a signer’s line', () => {
  it('known to have signed: by its transactions, at Safe’s service, by a delegation; a published private key', () => {
    const w = checkWords(
      answer({
        signers: [key(K1, sent(1)), key(K2, { state: 'at-service', signatures: 2 }), key(K3, sent(3), { delegated: true }), key(at(0xb4), notKnown, { published: true })],
        serviceHistory: { state: 'read', complete: true },
      }),
    )
    expect(w.signers.map((s) => [s.state, s.line.text, s.line.tip])).toEqual([
      ['danger', 'Key · has signed', 'It has sent 1 transaction on Sepolia, so its public key is known.'],
      ['danger', 'Key · has signed', 'Safe’s Transaction Service holds 2 signatures by it for this Safe, which anyone can read, so its public key is known.'],
      ['danger', 'Key · has signed', 'It signed an EIP-7702 delegation, so its public key is known.'],
      ['danger', 'Key · private key is public', 'Its private key is published, as a development tool’s default account is: anyone can sign with it.'],
    ])
  })

  it('no signature seen, with Safe’s service read only in part: not found in the part read', () => {
    const w = checkWords(answer({ signers: [key(K1, notKnown)], serviceHistory: { state: 'read', complete: false } }))
    expect(w.signers[0].state).toBe('pending')
    expect(w.signers[0].line.text).toBe('No signature seen')
    expect(w.signers[0].line.tip).toBe(
      'No code on Sepolia: an ordinary key, or a Winterlock signer not created here yet. No transaction by it on Sepolia, and no signature in the part of this Safe’s history at Safe’s Transaction Service that was read: the service holds more. “Not seen” isn’t “never signed”: it may have signed on another network, for another Safe, or off chain, as a sign-in or a permit, which leaves no trace.',
    )
    keepsTheRules(w)
  })

  it('Safe’s service not read: “not checked”, never “not known”, for each reason', () => {
    const tips = (['off', 'not-indexed', 'rate-limited', 'failed'] as const).map((why) => {
      const w = checkWords(answer({ signers: [key(K1, notRead)], serviceHistory: { state: 'not-read', why } }))
      expect(w.signers[0]).toMatchObject({ state: 'unknown', line: { text: 'Signatures not checked' } })
      expect(w.signers[0].line.text + w.signers[0].line.tip).not.toMatch(/not known/)
      return w.signers[0].line.tip
    })
    expect(tips).toEqual([
      'No code on Sepolia: an ordinary key, or a Winterlock signer not created here yet. It has sent no transaction on Sepolia. Safe’s Transaction Service is switched off in Settings, so its signatures there weren’t checked.',
      'No code on Sepolia: an ordinary key, or a Winterlock signer not created here yet. It has sent no transaction on Sepolia. Safe’s Transaction Service has no record of this Safe yet, so its signatures there weren’t checked.',
      'No code on Sepolia: an ordinary key, or a Winterlock signer not created here yet. It has sent no transaction on Sepolia. Safe’s Transaction Service turned down more requests for now, so its signatures there weren’t checked. Check again in a minute.',
      'No code on Sepolia: an ordinary key, or a Winterlock signer not created here yet. It has sent no transaction on Sepolia. Safe’s Transaction Service didn’t answer, so its signatures there weren’t checked.',
    ])
  })

  it('a passkey, another Safe each way, a contract, a signer the RPC didn’t answer for', () => {
    const w = checkWords(
      answer({
        signers: [
          { address: at(0xd1), kind: 'passkey', quantumSafe: false },
          { address: at(0xd2), kind: 'safe', quantumSafe: true, class: 'hash-based' },
          { address: at(0xd3), kind: 'safe', quantumSafe: false, class: 'not-known' },
          { address: at(0xd7), kind: 'safe', quantumSafe: false, class: 'exposed' },
          { address: at(0xd4), kind: 'safe', quantumSafe: null, class: 'unknown' },
          { address: at(0xd5), kind: 'contract', quantumSafe: null },
          { address: at(0xd6), kind: 'unknown', quantumSafe: null },
        ],
      }),
    )
    expect(w.signers.map((s) => [s.state, s.line.text])).toEqual([
      ['danger', 'Passkey'],
      ['protected', 'Another Safe · protected'],
      ['pending', 'Another Safe · not protected yet'],
      // its own keys known to have signed can sign for it: danger, as a key that has signed
      ['danger', 'Another Safe · keys have signed'],
      ['unknown', 'Another Safe · can’t tell'],
      ['unknown', 'Contract · can’t tell'],
      ['unknown', 'Signer · not checked'],
    ])
    expect(w.signers.every((s) => s.line.tip)).toBe(true)
    keepsTheRules(w)
  })
})

describe('your own Winterlock signer, and other signers without code', () => {
  it('a predicted address alone cannot establish protection', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await settings(db, w)
    // your signer's address on a chain where it has no code yet
    const you = at(0x7e5)
    const safe = w.chain.addSafe({ owners: [PROPOSER.address, you], threshold: 2 }).address
    w.chain.setStorage(safe, 0n, SAFE_141.singletonL2)
    const words = checkWords(await checkSafeSigners(CHAIN, safe, { db, you }), { you })
    expect(words.signers.map((s) => [s.you, s.state, s.line.text])).toEqual([
      [false, 'danger', 'Key · has signed'],
      [true, 'unknown', 'Signer not deployed'],
    ])
    expect(words.verdict).toMatchObject({ kind: 'cannot-tell', title: 'Can’t tell' })
    expect(words.signers[1].line.tip).toContain('There is no code at this address on Sepolia')
    expect(words.way?.replace.marked).toEqual([PROPOSER.address])
    expect(words.way?.raise).toBeNull()
    // read without knowing it is yours, the same address is a key, and the Safe not protected yet
    expect(checkWords(await checkSafeSigners(CHAIN, safe, { db })).verdict.title).toBe('Not protected yet')
  })

  it('another signer without code: never called a key in its line; its tip says it may be a Winterlock signer not created here yet', () => {
    const w = checkWords(answer({ signers: [standard(W1), key(K1, notKnown), key(K2, notRead)], serviceHistory: { state: 'read', complete: true } }), { you: W1 })
    expect(w.signers.slice(1).map((s) => s.line.text)).toEqual(['No signature seen', 'Signatures not checked'])
    for (const s of w.signers.slice(1)) {
      expect(s.line.text).not.toMatch(/\bkey\b/i)
      expect(s.line.tip).toMatch(/^No code on Sepolia: an ordinary key, or a Winterlock signer not created here yet\. /)
    }
    keepsTheRules(w)
  })
})

describe('another person’s Winterlock signer, as the wallet’s read labels it (Max, Q246)', () => {
  const contract = (address: Address): Signer => ({ address, kind: 'contract', quantumSafe: null })
  const W3 = at(0xa3)
  const X = at(0xc1)
  const labels = (...a: Address[]) => Object.fromEntries(a.map((x) => [x.toLowerCase(), { kind: 'winterlock' as const }]))

  it('shown as a Winterlock signer, never marked “To replace”; with no other signer to replace, no way forward and no word of one', () => {
    const r = answer({
      signers: [contract(W1), contract(W2), contract(W3)],
      verdict: { kind: 'cannot-tell', reasons: ['unknown-owners'] },
      wayForward: { replace: { count: 1, candidates: [W2, W3], choice: null }, raiseThreshold: null },
    })
    // unlabelled, as before: both may be the one
    expect(checkWords(r, { you: W1 }).signers.map((s) => s.toReplace)).toEqual([false, true, true])
    const w = checkWords(r, { you: W1, kinds: labels(W1, W2, W3) })
    // yours said as yours (#372), the same label
    expect(w.signers.map((s) => [s.line.text, s.toReplace])).toEqual([
      ['Your Winterlock signer', false],
      ['Winterlock signer', false],
      ['Winterlock signer', false],
    ])
    expect(w.way).toBeNull()
    expect(w.verdict).toEqual(checkWords(answer({ ...r, wayForward: null })).verdict)
    expect(w.verdict.tip).not.toMatch(/To replace/)
    keepsTheRules(w)
  })

  it('the way forward among the others: the keys alone are marked, and named keys', () => {
    const r = answer({
      threshold: 2,
      signers: [contract(W1), contract(W2), key(K1, sent(3)), key(K2, sent(1))],
      wayForward: { replace: { count: 1, candidates: [K1, K2, W2], choice: null }, raiseThreshold: null },
    })
    expect(checkWords(r, { you: W1 }).way?.replace.text).toBe('Replace a signer with a hash-based signer')
    const w = checkWords(r, { you: W1, kinds: labels(W1, W2) })
    expect(w.signers.map((s) => s.toReplace)).toEqual([false, false, true, true])
    expect(w.way?.replace).toMatchObject({ text: 'Replace a key with a hash-based signer', keys: true, among: [K1, K2], marked: [K1, K2] })
    expect(w.verdict.tip).toMatch(/Replacing one of the keys marked “To replace” with a verified hash-based signer means one must sign; adding one alone doesn’t\.$/)
    keepsTheRules(w)
  })

  it('its choice stands where it names none of them; the others are the choice where they’re as many as it needs; too few, none', () => {
    const r = (count: number, candidates: Address[], choice: Address[] | null) =>
      answer({ signers: [contract(W1), contract(W2), key(K1, sent(1)), contract(X)], wayForward: { replace: { count, candidates, choice }, raiseThreshold: null } })
    const kinds = labels(W1, W2)
    expect(checkWords(r(1, [K1, X, W2], [K1]), { you: W1, kinds }).way?.replace.marked).toEqual([K1])
    expect(checkWords(r(2, [K1, X, W2], null), { you: W1, kinds }).way?.replace).toMatchObject({ among: [K1, X], marked: [K1, X], key: null })
    expect(checkWords(r(3, [K1, X, W2], [K1, X, W2]), { you: W1, kinds }).way).toBeNull()
  })
})

describe('a signer the check can’t tell', () => {
  it('an unclassified contract or a standard owner with unknown verification: never protected, “can’t tell”', () => {
    const w = checkWords(
      answer({
        signers: [
          { address: W1, kind: 'contract', quantumSafe: null },
          { address: W2, kind: 'hash-based', quantumSafe: null },
          { address: at(0xd8), kind: 'passkey', quantumSafe: null },
        ],
        verdict: { kind: 'cannot-tell', reasons: ['unknown-owners'] },
      }),
    )
    expect(w.signers.map((s) => [s.state, s.line.text])).toEqual([
      ['unknown', 'Contract · can’t tell'],
      ['unknown', 'Standard owner · can’t tell'],
      // Safe's shared passkey signer with no key set up, worded as the library words it
      ['unknown', 'Passkey · no key set up'],
    ])
    expect(w.signers[2].line.tip).toBe('A shared passkey signer with no key set up for this Safe: it can’t sign until one is.')
    expect(w.signers.every((s) => s.state !== 'protected')).toBe(true)
    keepsTheRules(w)
  })

  it('a way forward that may replace one: “a signer”, never “a key”', () => {
    const c = at(0xc1)
    const signers: Signer[] = [{ address: c, kind: 'contract', quantumSafe: null }, key(K1, sent(1)), key(K2, sent(1))]
    const one = checkWords(answer({ signers, wayForward: { replace: { count: 1, candidates: [K1, K2, c], choice: null }, raiseThreshold: { to: 3 } } }))
    expect(one.way?.replace).toMatchObject({ text: 'Replace a signer with a hash-based signer', key: null, keys: false, first: K1 })
    const two = checkWords(answer({ threshold: 1, signers, wayForward: { replace: { count: 2, candidates: [K1, K2, c], choice: null }, raiseThreshold: null } }))
    expect(two.way?.replace.text).toBe('Replace 2 signers with hash-based signers')
    // the choice made: the words follow it
    const named = checkWords(answer({ signers, wayForward: { replace: { count: 2, candidates: [K1, K2, c], choice: [K1, K2] }, raiseThreshold: null } }))
    expect(named.way?.replace).toMatchObject({ text: 'Replace 2 keys with hash-based signers', keys: true })
    for (const w of [one, two, named]) keepsTheRules(w)
  })
})

describe('the way forward in the verdict’s tip', () => {
  const c = at(0xc1)
  const signers: Signer[] = [{ address: c, kind: 'contract', quantumSafe: null }, key(K1, sent(1)), key(K2, sent(1))]
  const way = (w: CheckWords) => w.verdict.tip.slice(w.verdict.tip.indexOf('Replacing'))

  it('one short sentence after its reason, wherever there is a way forward: the signers marked “To replace”, and that adding one doesn’t do it', () => {
    const named = checkWords(answer({ signers, wayForward: { replace: { count: 1, candidates: [K1, K2, c], choice: [K1] }, raiseThreshold: { to: 3 } } }))
    expect(way(named)).toBe('Replacing the key marked “To replace” with a verified hash-based signer means one must sign; adding one alone doesn’t.')
    const anyKey = checkWords(answer({ signers: signers.slice(1), wayForward: { replace: { count: 1, candidates: [K1, K2], choice: null }, raiseThreshold: { to: 3 } } }))
    expect(way(anyKey)).toBe('Replacing one of the keys marked “To replace” with a verified hash-based signer means one must sign; adding one alone doesn’t.')
    const anySigner = checkWords(answer({ signers, wayForward: { replace: { count: 1, candidates: [K1, K2, c], choice: null }, raiseThreshold: { to: 3 } } }))
    expect(way(anySigner)).toBe('Replacing one of the signers marked “To replace” with a verified hash-based signer means one must sign; adding one alone doesn’t.')
    const both = checkWords(answer({ threshold: 1, signers, wayForward: { replace: { count: 2, candidates: [K1, K2, c], choice: [K1, K2] }, raiseThreshold: null } }))
    expect(way(both)).toBe('Replacing the 2 keys marked “To replace” with verified hash-based signers means one must sign; adding one alone doesn’t.')
    const twoOf = checkWords(answer({ threshold: 1, signers, wayForward: { replace: { count: 2, candidates: [K1, K2, c], choice: null }, raiseThreshold: null } }))
    expect(way(twoOf)).toBe('Replacing 2 of the signers marked “To replace” with verified hash-based signers means one must sign; adding one alone doesn’t.')
    // after the reason, which stays as it was
    expect(named.verdict.tip).toMatch(/^2 of its signers can sign without a hash-based signer\. Their signatures rest on elliptic curves: .* once it has signed\. Replacing /)
    for (const w of [named, anyKey, anySigner, both, twoOf]) keepsTheRules(w)
  })

  it('none where there is no way forward', () => {
    const w = checkWords(answer({ threshold: 3, signers: [key(K1, sent(1)), key(K2, sent(1)), standard(W1)], verdict: { kind: 'protected' } }))
    expect(w.way).toBeNull()
    expect(w.verdict.tip).not.toMatch(/Replacing|To replace/)
  })
})

describe('the “To replace” mark', () => {
  const c = at(0xc1)
  const signers: Signer[] = [{ address: c, kind: 'contract', quantumSafe: null }, key(K1, sent(1)), key(K2, sent(1))]
  const marks = (w: CheckWords) => w.signers.filter((s) => s.toReplace).map((s) => s.address)

  it('on the one signer the check names, which the button then doesn’t name', () => {
    const w = checkWords(answer({ signers, wayForward: { replace: { count: 1, candidates: [K1, K2, c], choice: [K1] }, raiseThreshold: { to: 3 } } }))
    expect(marks(w)).toEqual([K1])
    expect(w.way?.replace).toMatchObject({ text: TEXTS.replaceIt, key: K1, marked: [K1] })
    expect(TEXTS.toReplace).toBe('To replace')
  })

  it('on every candidate where the check can’t tell which, and on the choice where it can', () => {
    const any = checkWords(answer({ signers: signers.slice(1), wayForward: { replace: { count: 1, candidates: [K1, K2], choice: null }, raiseThreshold: { to: 3 } } }))
    expect(any.way?.replace.text).toBe('Replace a key with a hash-based signer')
    expect(marks(any)).toEqual([K1, K2])
    const chosen = checkWords(answer({ threshold: 1, signers, wayForward: { replace: { count: 2, candidates: [K1, K2, c], choice: [K1, K2] }, raiseThreshold: null } }))
    expect(marks(chosen)).toEqual([K1, K2])
    const open = checkWords(answer({ threshold: 1, signers, wayForward: { replace: { count: 2, candidates: [K1, K2, c], choice: null }, raiseThreshold: null } }))
    expect(marks(open)).toEqual([c, K1, K2])
  })

  it('nowhere without a way forward, and never on your own signer', () => {
    expect(marks(checkWords(answer({ signers: [standard(W1), key(K1, sent(1)), standard(W2)], verdict: { kind: 'protected' } }), { you: W1 }))).toEqual([])
    const w = checkWords(answer({ signers: [standard(W1), key(K1, sent(1)), key(K2, notKnown)], serviceHistory: { state: 'read', complete: true }, wayForward: { replace: { count: 1, candidates: [K1, K2], choice: [K1] }, raiseThreshold: { to: 3 } } }), { you: W1 })
    expect(w.signers.map((s) => [s.you, s.toReplace])).toEqual([
      [true, false],
      [false, true],
      [false, false],
    ])
  })
})

describe('raising the threshold', () => {
  const way = { replace: { count: 1, candidates: [K1, K2], choice: [K1] }, raiseThreshold: { to: 3 } }
  it('names a verified signer only when the check found one', () => {
    expect(checkWords(answer({ signers: [standard(W1), key(K1, sent(1)), key(K2, sent(1))], wayForward: way })).way?.raise).toEqual({ text: 'Or require the hash-based signer: 3 of 3', to: 3 })
    expect(checkWords(answer({ signers: [standard(W1), key(K1, sent(1)), key(K2, sent(1)), standard(W2)], threshold: 3, wayForward: { ...way, raiseThreshold: { to: 4 } } })).way?.raise?.text).toBe('Or require a hash-based signer: 4 of 4')
    const other = checkWords(answer({ signers: [{ address: W1, kind: 'hash-based', quantumSafe: true }, key(K1, sent(1)), key(K2, sent(1))], wayForward: way }))
    expect(other.way?.raise?.text).toBe('Or require the hash-based signer: 3 of 3')
    const none = checkWords(answer({ signers: [{ address: W1, kind: 'unknown', quantumSafe: null }, key(K1, sent(1)), key(K2, sent(1))], verdict: { kind: 'cannot-tell', reasons: ['unknown-owners'] }, wayForward: way }))
    expect(none.way?.raise?.text).toBe('Or raise the threshold to 3 of 3')
  })
})

describe('no answer', () => {
  it('one plain sentence each; trying again only where it can help', () => {
    const f = (e: unknown, chain = 11155111) => failureWords(e, chain)
    expect(f(new SafeCheckError('unsupported-network'), 421614)).toEqual({ text: 'Signers can’t be checked on Arbitrum Sepolia yet.', retry: false, failed: false })
    expect(f(new SafeCheckError('no-contract'))).toEqual({ text: 'There’s no Safe at this address on Sepolia yet.', retry: false, failed: false })
    expect(f(new SafeCheckError('not-a-safe'))).toEqual({ text: 'This address isn’t a Safe on Sepolia.', retry: false, failed: false })
    expect(f(new SafeCheckError('wrong-chain'))).toEqual({ text: 'Your RPC endpoint for Sepolia is on another network.', retry: false, failed: true })
    expect(f(new SafeCheckError('rpc', 'unreachable'))).toEqual({ text: 'Your RPC endpoint didn’t answer.', retry: true, failed: true })
    expect(f(new SafeCheckError('rpc', 'rate-limited')).text).toBe('Your RPC endpoint is limiting requests: try again in a minute.')
    expect(f(new SafeCheckError('rpc')).text).toBe('Your RPC endpoint refused the request.')
    expect(f(new Error('boom'))).toEqual({ text: 'The signers couldn’t be checked.', retry: true, failed: true })
    // the check's own errors, read through it: nothing at the address; the RPC down
    for (const x of [f(new SafeCheckError('rpc', 'unreachable')), f(new SafeCheckError('no-contract'))]) expect(x.text.split(/[.!?](\s|$)/).filter((p) => p.trim()).length).toBe(1)
  })
})
