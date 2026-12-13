// The Safe check's words (src/screens/safe-check.tsx): each signer's short line and tip, the
// verdict and its tip, the way forward and the failures, per case. The view models are written out
// here, as lib/safe-check.ts answers them; the play page's team Safe is read through the check.

import { IDBFactory } from 'fake-indexeddb'
import { type Address, getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { joinState } from '../src/lib/admin-join'
import { ctxFor } from '../src/lib/chain'
import { getAdminDevice, openDb } from '../src/lib/db'
import { type SafeSigners, SafeCheckError, type Signer, checkSafeSigners } from '../src/lib/safe-check'
import { STATES } from '../src/play/states'
import { CHAIN, OWNER, PROPOSER, SAFE as TEAM, THIRD_OWNER, network, settings, standIns } from '../src/play/world'
import { type CheckWords, TEXTS, checkWords, failureWords } from '../src/screens/safe-check'

afterEach(() => vi.unstubAllGlobals())

const at = (n: number): Address => getAddress(`0x${n.toString(16).padStart(40, '0')}`)
const short = (a: Address) => `${a.slice(0, 8)}…${a.slice(-6)}`
const W1 = at(0xa1)
const W2 = at(0xa2)
const K1 = at(0xb1)
const K2 = at(0xb2)
const K3 = at(0xb3)

const winterlock = (address: Address): Signer => ({ address, kind: 'winterlock', quantumSafe: true })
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
  return [w.needs, ...w.signers.flatMap((s) => [s.line.text, s.line.tip ?? '']), w.verdict.title, w.verdict.tip, w.way?.replace.text ?? '', w.way?.replace.tip ?? '', w.way?.raise?.text ?? '', w.warning ?? ''].filter(Boolean)
}

/** The rules every answer keeps: no "never signed" but in its own denial, no "swap", no adding as
 * the way forward, no claim stronger than "designed to resist quantum computers". */
function keepsTheRules(w: CheckWords) {
  for (const s of sentences(w)) {
    expect(s.replace('That isn’t “never signed”', ''), s).not.toMatch(/never signed/i)
    expect(s, s).not.toMatch(/swap|quantum-proof|quantum-safe|immune|unbreakable/i)
    if (/quantum computers/.test(s)) expect(s, s).toMatch(/designed to resist quantum computers/)
  }
  if (w.way) expect(`${w.way.replace.text} ${w.way.raise?.text ?? ''}`).not.toMatch(/\badd/i)
}

describe('the play page’s team Safe', () => {
  it('2 of 3: you, the proposer who has signed, the third owner not known to have; not protected; replace the proposer or require the Winterlock signer', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await settings(db, w)
    const r = await checkSafeSigners(CHAIN, TEAM, { db })
    const words = checkWords(r, { you: OWNER })
    expect(words.needs).toBe('signers must sign')
    expect(words.signers.map((s) => [s.you, s.state, s.line.text])).toEqual([
      [true, 'protected', 'Winterlock signer'],
      [false, 'danger', 'Ordinary key · has signed before'],
      [false, 'pending', 'Ordinary key · not known to have signed'],
    ])
    expect(words.signers[1].line.tip).toBe('It has sent 4 transactions on Sepolia, so its public key is known.')
    expect(words.signers[2].line.tip).toBe(
      'No transaction by it on Sepolia, and no signature at Safe’s Transaction Service for this Safe. That isn’t “never signed”: it may have signed on another network, for another Safe, or off chain, as a sign-in or a permit, which leaves no trace.',
    )
    expect(words.verdict).toEqual({
      kind: 'not-protected',
      title: 'Not quantum-protected yet',
      tip: '2 of its signers can sign without the Winterlock signer. Their signatures rest on elliptic curves: whoever could work out a private key from its public key could sign with it, and a key’s public key is known once it has signed.',
    })
    expect(words.way?.replace).toMatchObject({ text: `Replace ${short(PROPOSER.address)} with a Winterlock signer`, key: PROPOSER.address, first: PROPOSER.address, among: [PROPOSER.address, THIRD_OWNER] })
    expect(words.way?.raise).toEqual({ text: 'Or require the Winterlock signer: 3 of 3', to: 3 })
    expect(words.warning).toBeNull()
    keepsTheRules(words)
  })

  it('the safe-check state: the team Safe named to join it, this browser not joined yet', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    const state = STATES.find((s) => s.id === 'safe-check')!
    expect(state.route).toBe(`/join/${TEAM}/${CHAIN}`)
    await state.seed!(db, w)
    const dev = (await getAdminDevice(db))!
    const st = await joinState({ db, core: w.core }, dev, await ctxFor(db, CHAIN), TEAM)
    expect(st.kind).toBe('ready')
  })
})

describe('the verdict', () => {
  it('protected: whichever 2 sign, a Winterlock signer is among them; no way forward', () => {
    const w = checkWords(answer({ signers: [winterlock(W1), key(K1, sent(5)), winterlock(W2)], verdict: { kind: 'protected' } }), { you: W1 })
    expect(w.verdict.title).toBe('A Winterlock signer must sign')
    expect(w.verdict.tip).toBe('Whichever 2 of its 3 signers sign, at least one is a Winterlock signer, designed to resist quantum computers. The check covers who can sign for this Safe, nothing more.')
    expect(w.signers.map((s) => s.you)).toEqual([true, false, false])
    expect(w.way).toBeNull()
    keepsTheRules(w)
  })

  it('protected, all must sign, and one signer alone; a hash-based signer of another make', () => {
    expect(checkWords(answer({ threshold: 3, signers: [key(K1, sent(1)), key(K2, sent(1)), winterlock(W1)], verdict: { kind: 'protected' } })).verdict.tip).toMatch(/^All 3 of its signers must sign, and at least one is a Winterlock signer, designed to resist quantum computers\./)
    const one = checkWords(answer({ threshold: 1, signers: [winterlock(W1)], verdict: { kind: 'protected' } }))
    expect(one.needs).toBe('signer must sign')
    expect(one.verdict.tip).toMatch(/^Its one signer is a Winterlock signer, designed to resist quantum computers\./)
    const other = checkWords(answer({ threshold: 1, signers: [{ address: W1, kind: 'hash-based', quantumSafe: true }], verdict: { kind: 'protected' } }))
    expect(other.verdict.title).toBe('A hash-based signer must sign')
    expect(other.signers[0].line.text).toBe('Hash-based signer')
  })

  it('not protected, 1 of 1, an ordinary key: replacing it is the only way', () => {
    const w = checkWords(answer({ threshold: 1, signers: [key(K1, notKnown)], serviceHistory: { state: 'read', complete: true }, wayForward: { replace: { count: 1, candidates: [K1], choice: [K1] }, raiseThreshold: null } }))
    expect(w.verdict.tip).toMatch(/^Its one signer isn’t designed to resist quantum computers\. Its signatures rest on an elliptic curve:/)
    expect(w.way).toEqual({ replace: { text: `Replace ${short(K1)} with a Winterlock signer`, key: K1, tip: TEXTS.replaceTip, first: K1, among: [K1] }, raise: null })
    keepsTheRules(w)
  })

  it('not protected, no clear choice: a key, unnamed; two to replace: their number', () => {
    const both = checkWords(answer({ signers: [key(K1, sent(2)), key(K2, sent(1)), winterlock(W1)], wayForward: { replace: { count: 1, candidates: [K1, K2], choice: null }, raiseThreshold: { to: 3 } } }))
    expect(both.way?.replace).toMatchObject({ text: 'Replace a key with a Winterlock signer', key: null, first: K1, among: [K1, K2] })
    const two = checkWords(
      answer({ threshold: 2, signers: [key(K1, sent(2)), key(K2, sent(1)), key(K3, sent(1))], wayForward: { replace: { count: 2, candidates: [K1, K2, K3], choice: null }, raiseThreshold: null } }),
    )
    expect(two.verdict.tip).toMatch(/^None of its 3 signers is designed to resist quantum computers\./)
    expect(two.way?.replace.text).toBe('Replace 2 keys with Winterlock signers')
    // a signer it can't classify might be quantum-safe: not "none of its signers"
    const unread = checkWords(answer({ signers: [key(K1, sent(2)), key(K2, sent(1)), { address: K3, kind: 'unknown', quantumSafe: null }] }))
    expect(unread.verdict.tip).toMatch(/^2 of its signers can sign without a Winterlock signer\. Their signatures rest on elliptic curves:/)
    keepsTheRules(both)
    keepsTheRules(two)
  })

  it('a module: never protected; it says a module can act without the signers', () => {
    const alone = checkWords(answer({ signers: [winterlock(W1), key(K1, sent(1)), winterlock(W2)], verdict: { kind: 'cannot-tell', reasons: ['modules'] }, modules: 1 }))
    expect(alone.verdict).toEqual({ kind: 'cannot-tell', title: 'A module can act without the signers', tip: 'The check doesn’t judge what a module can do, so it can’t call this Safe protected.' })
    expect(alone.warning).toBeNull()
    expect(checkWords(answer({ verdict: { kind: 'cannot-tell', reasons: ['modules'] }, modules: 2 })).verdict.title).toBe('2 modules can act without the signers')
    // not protected, with a module: the way forward alone doesn't make it protected, and a note says so
    const too = checkWords(
      answer({ signers: [winterlock(W1), key(K1, sent(1)), key(K2, sent(1))], modules: 1, wayForward: { replace: { count: 1, candidates: [K1, K2], choice: null }, raiseThreshold: { to: 3 } } }),
    )
    expect(too.verdict.title).toBe('Not quantum-protected yet')
    expect(too.warning).toBe('A module can also act without the signers.')
    for (const w of [alone, too]) for (const s of sentences(w)) expect(s).not.toMatch(/^Protected|is protected/)
  })

  it('can’t tell: a signer it can’t classify, a contract not Safe’s own, a threshold of 0', () => {
    const c = at(0xc1)
    const unknown = checkWords(
      answer({ signers: [{ address: c, kind: 'contract', quantumSafe: null }, key(K1, sent(1)), winterlock(W1)], verdict: { kind: 'cannot-tell', reasons: ['unknown-owners'] }, wayForward: { replace: { count: 1, candidates: [K1, c], choice: [K1] }, raiseThreshold: { to: 3 } } }),
    )
    expect(unknown.verdict).toEqual({ kind: 'cannot-tell', title: 'Can’t tell', tip: 'The check can’t tell how one of its signers signs, and that could make the difference.' })
    expect(unknown.signers[0]).toMatchObject({ state: 'unknown', line: TEXTS.contract })
    expect(unknown.way?.replace.text).toBe(`Replace ${short(K1)} with a Winterlock signer`)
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
      ['danger', 'Ordinary key · has signed before', 'It has sent 1 transaction on Sepolia, so its public key is known.'],
      ['danger', 'Ordinary key · has signed before', 'Safe’s Transaction Service holds 2 signatures by it for this Safe, which anyone can read, so its public key is known.'],
      ['danger', 'Ordinary key · has signed before', 'It signed an EIP-7702 delegation, so its public key is known.'],
      ['danger', 'Ordinary key · its private key is public', 'Its private key is published, as a development tool’s default account is: anyone can sign with it.'],
    ])
  })

  it('not known to have signed, with Safe’s service read only in part: not found in the part read', () => {
    const w = checkWords(answer({ signers: [key(K1, notKnown)], serviceHistory: { state: 'read', complete: false } }))
    expect(w.signers[0].state).toBe('pending')
    expect(w.signers[0].line.text).toBe('Ordinary key · not known to have signed')
    expect(w.signers[0].line.tip).toBe(
      'No transaction by it on Sepolia, and no signature in the part of this Safe’s history at Safe’s Transaction Service that was read: the service holds more. That isn’t “never signed”: it may have signed on another network, for another Safe, or off chain, as a sign-in or a permit, which leaves no trace.',
    )
    keepsTheRules(w)
  })

  it('Safe’s service not read: “not checked”, never “not known”, for each reason', () => {
    const tips = (['off', 'not-indexed', 'rate-limited', 'failed'] as const).map((why) => {
      const w = checkWords(answer({ signers: [key(K1, notRead)], serviceHistory: { state: 'not-read', why } }))
      expect(w.signers[0]).toMatchObject({ state: 'unknown', line: { text: 'Ordinary key · signatures not checked' } })
      expect(w.signers[0].line.text + w.signers[0].line.tip).not.toMatch(/not known/)
      return w.signers[0].line.tip
    })
    expect(tips).toEqual([
      'It has sent no transaction on Sepolia. Safe’s Transaction Service is switched off in Settings, so its signatures there weren’t checked.',
      'It has sent no transaction on Sepolia. Safe’s Transaction Service has no record of this Safe yet, so its signatures there weren’t checked.',
      'It has sent no transaction on Sepolia. Safe’s Transaction Service turned down more requests for now, so its signatures there weren’t checked. Check again in a minute.',
      'It has sent no transaction on Sepolia. Safe’s Transaction Service didn’t answer, so its signatures there weren’t checked.',
    ])
  })

  it('a passkey, another Safe each way, a contract, a signer the RPC didn’t answer for', () => {
    const w = checkWords(
      answer({
        signers: [
          { address: at(0xd1), kind: 'passkey', quantumSafe: false },
          { address: at(0xd2), kind: 'safe', quantumSafe: true },
          { address: at(0xd3), kind: 'safe', quantumSafe: false },
          { address: at(0xd4), kind: 'safe', quantumSafe: null },
          { address: at(0xd5), kind: 'contract', quantumSafe: null },
          { address: at(0xd6), kind: 'unknown', quantumSafe: null },
        ],
      }),
    )
    expect(w.signers.map((s) => [s.state, s.line.text])).toEqual([
      ['danger', 'Passkey'],
      ['protected', 'Another Safe · protected'],
      ['pending', 'Another Safe · not protected yet'],
      ['unknown', 'Another Safe · can’t tell'],
      ['unknown', 'Contract · can’t tell how it signs'],
      ['unknown', 'Signer · not checked'],
    ])
    expect(w.signers.every((s) => s.line.tip)).toBe(true)
    keepsTheRules(w)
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
