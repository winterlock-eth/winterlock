// A Safe's owners and threshold (#40): the calls that change them, read back; what the owners and
// threshold become, or why the Safe refuses (OwnerManager's checks); and what the member is told.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { type Address, type Hex, bytesToHex, concat, encodeFunctionData, getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { adminOwnerProxy, ctxFor, safeState } from '../src/lib/chain'
import { openDb } from '../src/lib/db'
import { OWNER_ABI, SENTINEL, afterChange, decodeOwnerChange, ownerChangeData, prevOwnerOf } from '../src/lib/owner-calls'
import { explainOwnerChange } from '../src/lib/owners'
import { decode, safeTx } from '../src/lib/safe'
import { checkSafeSigners } from '../src/lib/safe-check'
import { CHAIN, OWNER, PROPOSER, SAFE as TEAM, THIRD_OWNER, network, settings, standIns } from '../src/play/world'
import { type Form, canReview, checkActions, formCall } from '../src/screens/owners'
import { checkWords } from '../src/screens/safe-check'

const a = (n: number) => getAddress(`0x${n.toString(16).padStart(40, '0')}`)
const SAFE = a(0x5afe)
const [A, B, C, D] = [a(0xa1), a(0xb2), a(0xc3), a(0xd4)]

describe('the calls that change signers', () => {
  it('works out the previous signer from getOwners’ order', () => {
    expect(prevOwnerOf([A, B, C], A)).toBe(SENTINEL)
    expect(prevOwnerOf([A, B, C], C)).toBe(B)
    expect(() => prevOwnerOf([A, B], D)).toThrow(/isn’t a signer/)
  })

  it('reads each call back as it was made', () => {
    const owners = [A, B, C]
    expect(decodeOwnerChange(ownerChangeData(owners, { kind: 'add', owner: D, threshold: 2 }))).toEqual({ kind: 'add', owner: D, threshold: 2 })
    expect(decodeOwnerChange(ownerChangeData(owners, { kind: 'remove', owner: B, threshold: 1 }))).toEqual({ kind: 'remove', prevOwner: A, owner: B, threshold: 1 })
    expect(decodeOwnerChange(ownerChangeData(owners, { kind: 'swap', oldOwner: A, newOwner: D }))).toEqual({ kind: 'swap', prevOwner: SENTINEL, oldOwner: A, newOwner: D })
    expect(decodeOwnerChange(ownerChangeData(owners, { kind: 'threshold', threshold: 3 }))).toEqual({ kind: 'threshold', threshold: 3 })
  })

  it('anything else, or bytes after the arguments, isn’t a signer change', () => {
    const add = ownerChangeData([A], { kind: 'add', owner: B, threshold: 2 })
    expect(decodeOwnerChange(concat([add, '0x00']))).toBeNull()
    expect(decodeOwnerChange('0xa9059cbb')).toBeNull()
    // setGuard is the Safe's too, but not an owner change: decode keeps it as a Safe setting
    expect(decodeOwnerChange('0xe19a9dd9000000000000000000000000000000000000000000000000000000000000dead')).toBeNull()
  })

  it('a Safe transaction to itself that changes signers decodes as one; with ETH it doesn’t', () => {
    const data = ownerChangeData([A], { kind: 'add', owner: B, threshold: 2 })
    const d = decode(safeTx({ to: SAFE, value: 0n, data, nonce: 0n }), SAFE)
    expect(d.decoded).toEqual({ kind: 'owners', change: { kind: 'add', owner: B, threshold: 2 } })
    expect(d.warnings).toContain('This changes who controls the Safe')
    expect(decode(safeTx({ to: SAFE, value: 1n, data, nonce: 0n }), SAFE).decoded.kind).toBe('self')
    // the same call to another address is that address's business
    expect(decode(safeTx({ to: C, value: 0n, data, nonce: 0n }), SAFE).decoded.kind).toBe('raw')
  })
})

describe('the signers and threshold after a change (OwnerManager’s checks)', () => {
  const owners = [A, B]
  it('adds at the head of the list, as Safe does', () => {
    expect(afterChange(SAFE, owners, 1, { kind: 'add', owner: C, threshold: 2 })).toEqual({ owners: [C, A, B], threshold: 2 })
  })
  it('refuses what the Safe refuses', () => {
    expect(afterChange(SAFE, owners, 1, { kind: 'add', owner: B, threshold: 1 })).toMatchObject({ fails: expect.stringMatching(/GS204/) })
    expect(afterChange(SAFE, owners, 1, { kind: 'add', owner: SAFE, threshold: 1 })).toMatchObject({ fails: expect.stringMatching(/GS203/) })
    expect(afterChange(SAFE, owners, 1, { kind: 'add', owner: C, threshold: 4 })).toMatchObject({ fails: expect.stringMatching(/GS201/) })
    expect(afterChange(SAFE, owners, 1, { kind: 'threshold', threshold: 0 })).toMatchObject({ fails: expect.stringMatching(/GS202/) })
    expect(afterChange(SAFE, owners, 1, { kind: 'remove', prevOwner: SENTINEL, owner: B, threshold: 1 })).toMatchObject({ fails: expect.stringMatching(/GS205/) })
    expect(afterChange(SAFE, owners, 2, { kind: 'remove', prevOwner: A, owner: B, threshold: 2 })).toMatchObject({ fails: expect.stringMatching(/GS201/) })
  })
  it('removes, swaps in place, and changes the threshold', () => {
    expect(afterChange(SAFE, owners, 2, { kind: 'remove', prevOwner: A, owner: B, threshold: 1 })).toEqual({ owners: [A], threshold: 1 })
    expect(afterChange(SAFE, owners, 2, { kind: 'swap', prevOwner: SENTINEL, oldOwner: A, newOwner: C })).toEqual({ owners: [C, B], threshold: 2 })
    expect(afterChange(SAFE, owners, 2, { kind: 'threshold', threshold: 1 })).toEqual({ owners, threshold: 1 })
  })
})

describe('what the member is told', () => {
  const ownerCode = new Uint8Array(20).fill(0x11)
  const proxy = adminOwnerProxy(bytesToHex(ownerCode))
  const codes: Record<string, Hex> = { [A.toLowerCase()]: proxy, [B.toLowerCase()]: proxy, [D.toLowerCase()]: '0x6080' }
  const ctx = { chain: { name: 'Sepolia' }, client: { getCode: async ({ address }: { address: Address }) => codes[address.toLowerCase()] } } as never
  const core = { call: async () => ({ code: ownerCode }) } as never
  const explain = (owners: Address[], threshold: number, change: Parameters<typeof explainOwnerChange>[4], me = A) => explainOwnerChange(ctx, core, SAFE, { owners, threshold }, change, me)

  it('a new signer without code: may be a Winterlock signer not created here yet; compare it', async () => {
    const v = await explain([A], 1, { kind: 'add', owner: C, threshold: 2 })
    expect(v.after).toEqual({ owners: [C, A], threshold: 2 })
    expect(v.kinds.get(A.toLowerCase())).toBe('you')
    expect(v.kinds.get(C.toLowerCase())).toBe('no-code')
    expect(v.warnings.join(' ')).toMatch(/has no code on Sepolia.*first and last 8 characters/)
    expect(v.warnings.join(' ')).toMatch(/Every signer must sign from now on \(2 of 2\)/)
  })

  it('a Winterlock signer added: no warning about it; another contract: one', async () => {
    expect((await explain([A], 1, { kind: 'add', owner: B, threshold: 1 })).warnings).toEqual(['Any one signer alone can move everything the Safe holds from now on.'])
    expect((await explain([A], 1, { kind: 'add', owner: D, threshold: 1 })).warnings.join(' ')).toMatch(/a contract, but not a Winterlock signer/)
  })

  it('removing one’s own signer, and leaving no Winterlock signer', async () => {
    const v = await explain([A, D], 1, { kind: 'remove', prevOwner: SENTINEL, owner: A, threshold: 1 })
    expect(v.warnings.join(' ')).toMatch(/Your own signer leaves this Safe/)
    expect(v.warnings.join(' ')).toMatch(/No Winterlock signer is left/)
  })

  it('a change the Safe would refuse says so, with nothing after it', async () => {
    const v = await explain([A, B], 2, { kind: 'threshold', threshold: 3 })
    expect(v.fails).toMatch(/GS201/)
    expect(v.after).toBeUndefined()
  })
})

// Nothing in this repository renders preact: the form's pure parts, as the screen calls them.
describe('the replace form, from the Safe check’s button to the review', () => {
  afterEach(() => vi.unstubAllGlobals())

  it('the button (safe-check-replace) opens it on the key the check names; another chosen (swap-owner); review needs the comparison', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await settings(db, w)
    const way = checkWords(await checkSafeSigners(CHAIN, TEAM, { db, you: OWNER }), { you: OWNER }).way!
    // the button calls the check's act with where the change starts and the signers it may replace
    const opened: [Form, number | undefined][] = []
    checkActions((f, to) => opened.push([f, to])).replace(way.replace.first, way.replace.among)
    expect(opened).toEqual([[{ kind: 'swap', owner: PROPOSER.address, among: [PROPOSER.address, THIRD_OWNER] }, undefined]])
    // the select: the third owner instead
    const [[opens]] = opened
    if (opens.kind !== 'swap') throw new Error('not the replace form')
    const form: Form = { ...opens, owner: THIRD_OWNER }
    const NEW = a(0xe5)
    // owner-review: only once the new signer's address is given and compared (owner-compared)
    expect(canReview(form, null, false, 2, 2)).toBe(false)
    expect(canReview(form, NEW, false, 2, 2)).toBe(false)
    expect(canReview(form, NEW, true, 2, 2)).toBe(true)
    const ctx = await ctxFor(db, CHAIN)
    const st = await safeState(ctx, TEAM)
    const data = formCall(st.owners, form, NEW, st.threshold)
    expect(data).toBe(encodeFunctionData({ abi: OWNER_ABI, functionName: 'swapOwner', args: [PROPOSER.address, THIRD_OWNER, NEW] }))
    expect(data.slice(0, 10)).toBe('0xe318b52b')
    // the review: the change read back from the call, and the signers after it
    const change = decodeOwnerChange(data)!
    expect(change).toEqual({ kind: 'swap', prevOwner: PROPOSER.address, oldOwner: THIRD_OWNER, newOwner: NEW })
    const view = await explainOwnerChange(ctx, w.core, TEAM, st, change, OWNER)
    expect(view.fails).toBeUndefined()
    expect(view.after).toEqual({ owners: [OWNER, PROPOSER.address, NEW], threshold: 2 })
  })
})

// Max, 15 Dec (Q58): "reduce the gap from the address and the 'your winterlock signer' or 'an
// ordinary account' underneath". A signer's row, its short address over what it is
// (design/components.css, 11): the two lines on the tight leading with no gap, so 7.1 px of ground
// part the address (DM Mono, 14 px, no descenders) from the capitals under it (Atkinson Hyperlegible
// Next, 13 px), where the small leading and 4 px left 14.5. Q104: a modifier, .list-row__main--tight,
// on the rows whose words are an address over what it is, and on no other.
describe('a signer’s row', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
  const rule = (sel: string) => css.split(`\n${sel} {`)[1]?.split('}')[0] ?? ''
  const leading = (name: string) => Number(new RegExp(`--leading-${name}: ([\\d.]+);`).exec(tokens)![1])
  /** the ground between the address's baseline and the capitals under it, in px, at the leading `l` and gap `gap` */
  const ground = (l: number, gap: number) => {
    const under = (14 * l - 14 * (0.992 + 0.31)) / 2 + 14 * 0.31
    const over = (13 * l - 13 * (0.984 + 0.316)) / 2 + 13 * (0.984 - 0.668)
    return under + gap + over
  }

  it('stands its two lines on the tight leading with no gap between them', () => {
    expect(rule('.list-row__main--tight')).toMatch(/gap: 0;[\s\S]*line-height: var\(--leading-tight\)/)
    expect(rule('.list-row__main--tight > .list-row__meta')).toMatch(/line-height: var\(--leading-tight\)/)
    // the main's own gap stays, for the rows whose lines are separate facts or hold a box
    expect(rule('.list-row__main')).toContain('gap: var(--space-1);')
    expect(css).not.toContain('.list-row__main:has(')
    expect(ground(leading('tight'), 0)).toBeCloseTo(7.1, 1)
    expect(ground(leading('small'), 4)).toBeCloseTo(14.5, 1)
  })

  it('puts the short address first in the row’s words, what it is under it, and Remove at the row’s end', () => {
    const src = readFileSync(new URL('../src/screens/owners.tsx', import.meta.url), 'utf8')
    expect(src).toMatch(/<span class="list-row__main list-row__main--tight">\s*<ShortAddr value=\{o\} \/>/)
    expect(src).toMatch(/<span class="list-row__meta">\s*\{kinds\.get/)
    expect(src).toMatch(/<span class="list-row__side">\s*<button type="button" class="btn btn--secondary" data-testid=\{`remove-owner-\$\{i\}`\}/)
  })

  it('takes the modifier wherever a row’s words are an address over what it is: Signers, the signers after a change, a transaction’s signatures; and nowhere else', () => {
    const read = (f: string) => readFileSync(new URL(`../src/screens/${f}`, import.meta.url), 'utf8')
    const owners = read('owners.tsx')
    expect(owners).toMatch(/<span class="list-row__main list-row__main--tight">\s*<code>\{o\}<\/code>/)
    expect(owners.match(/list-row__main--tight/g)).toHaveLength(2)
    expect(read('transaction.tsx')).toMatch(/<span class="list-row__main list-row__main--tight">\s*<ShortAddr value=\{cf\.owner\} \/>/)
    for (const f of ['admin.tsx', 'admin-join.tsx', 'recipients.tsx', 'safe-home.tsx', 'safe-shared.tsx', 'switcher.tsx']) expect(read(f), f).not.toContain('list-row__main--tight')
  })
})
