// The switcher's pieces (lib/account-menu.ts) and the screen bar's menu (ui.tsx, barActions): the
// account's two lines on each network, the three Safes used last and "Show all", hiding a Safe and
// showing it again, renaming it, and what each menu holds, in order.

import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { RECENT, TEXTS, accountLines, explorerUrl, hideSafe, menuParts, renameSafe, safeActions } from '../src/lib/account-menu'
import { type JoinedSafe, addSafe, joinedSafes, updateSafe } from '../src/lib/admin-join'
import { CHAINS } from '../src/lib/chains'
import { chooseSafe } from '../src/lib/current'
import { soloSafe } from '../src/lib/solo'
import { BAR_TEXTS, barActions } from '../src/ui'
import { freshDb, randAddress } from './helpers'

const SEPOLIA = 11155111
const owner = randAddress()
const wallet = soloSafe(owner)
const team = (n: number, from = 0): JoinedSafe[] => Array.from({ length: n }, (_, i) => ({ chain: SEPOLIA, safe: randAddress(), at: from + i }))

describe('the account on two lines', () => {
  it('on each network: the name, then the network’s mark and the short address, the network said for a screen reader and in the tip', () => {
    const marks: Record<number, string> = { 11155111: 'sepolia', 421614: 'arbitrum', 11155420: 'op', 1: 'ethereum', 10: 'op', 42161: 'arbitrum' }
    for (const c of CHAINS) {
      const l = accountLines({ chain: c.id, safe: wallet }, owner)
      expect(l).toEqual({ name: 'Winterlock Wallet', mark: marks[c.id], said: `${c.name} · `, tip: c.name })
      expect(accountLines({ chain: c.id, safe: randAddress() }, owner)).toMatchObject({ name: 'Safe', mark: marks[c.id], tip: c.name })
    }
  })

  it('the wallet before it is created: “Your wallet”, the note with the network, not on its own line', () => {
    expect(accountLines({ chain: SEPOLIA, safe: wallet }, owner, true)).toEqual({ name: 'Your wallet', mark: 'sepolia', said: 'Sepolia · not created yet · ', tip: 'Sepolia · not created yet' })
  })

  it('a renamed Safe by its name; a team Safe’s address is its second line, not part of its name', () => {
    const safe = randAddress()
    expect(accountLines({ chain: SEPOLIA, safe, name: 'Treasury' }, owner).name).toBe('Treasury')
    expect(accountLines({ chain: SEPOLIA, safe }, owner).name).not.toContain(safe.slice(0, 8))
  })
})

describe('the Safes used last', () => {
  it(`lists the wallet apart, a row a network, then the ${RECENT} Safes used last, the one chosen first, and the rest under “Show all”`, () => {
    const safes = team(5)
    safes[1].used = 100
    safes[3].used = 50
    const own = [{ chain: SEPOLIA, safe: wallet, at: 0, solo: true }, { chain: 1, safe: wallet, at: 9, solo: true }]
    const p = menuParts([...own, ...safes], owner, { chain: SEPOLIA, safe: safes[0].safe })
    expect(p.wallets).toEqual(own)
    // chosen first, then by when they were used, a Safe never chosen by when it was joined
    expect(p.recent.map((s) => s.safe)).toEqual([safes[0].safe, safes[1].safe, safes[3].safe])
    expect(p.more.map((s) => s.safe)).toEqual([safes[4].safe, safes[2].safe])
  })

  it('three or fewer: nothing under “Show all”', () => {
    const p = menuParts(team(RECENT), owner, null)
    expect(p.recent).toHaveLength(RECENT)
    expect(p.more).toEqual([])
  })

  it('choosing a Safe notes it, so it leads the list from then on', async () => {
    const { db } = await freshDb()
    const [a, b, c, d] = team(4).map((s) => s.safe)
    for (const s of [a, b, c, d]) await addSafe(db, SEPOLIA, s)
    let now = Date.now()
    const clock = vi.spyOn(Date, 'now').mockImplementation(() => (now += 1_000))
    await chooseSafe(db, SEPOLIA, a)
    await chooseSafe(db, SEPOLIA, d)
    clock.mockRestore()
    const l = await joinedSafes(db)
    expect(l.find((s) => s.safe === d)!.used).toBeGreaterThan(l.find((s) => s.safe === a)!.used!)
    // with the chosen one forgotten, the notes alone order them
    expect(menuParts(l, owner, null).recent[0].safe).toBe(d)
  })
})

describe('hiding a Safe and showing it again', () => {
  it('a hidden Safe leaves the three, comes back under “Show all” marked hidden, and Show again puts it back', async () => {
    const { db } = await freshDb()
    const safes = team(2, 10)
    for (const s of safes) await addSafe(db, SEPOLIA, s.safe)
    await hideSafe(db, SEPOLIA, safes[0].safe, true)
    let l = await joinedSafes(db)
    expect(l.find((s) => s.safe === safes[0].safe)?.hidden).toBe(true)
    let p = menuParts(l, owner, null)
    expect(p.recent.map((s) => s.safe)).toEqual([safes[1].safe])
    expect(p.more.map((s) => [s.safe, s.hidden])).toEqual([[safes[0].safe, true]])
    expect(safeActions(p.more[0])).toEqual(['rename', 'copy', 'explorer', 'show'])

    await hideSafe(db, SEPOLIA, safes[0].safe, false)
    l = await joinedSafes(db)
    expect(l.find((s) => s.safe === safes[0].safe)).not.toHaveProperty('hidden')
    p = menuParts(l, owner, null)
    expect(p.recent).toHaveLength(2)
    expect(p.more).toEqual([])
  })

  it('hidden after the three: the visible ones first, the hidden last', () => {
    const safes = team(5)
    safes[4].hidden = true
    const p = menuParts(safes, owner, null)
    expect(p.recent.map((s) => s.safe)).toEqual([safes[3].safe, safes[2].safe, safes[1].safe])
    expect(p.more.map((s) => s.safe)).toEqual([safes[0].safe, safes[4].safe])
  })
})

describe('renaming a Safe', () => {
  it('keeps the name in the list of Safes, as the address book keeps one, and an empty name gives the Safe its own back', async () => {
    const { db } = await freshDb()
    const safe = randAddress()
    await addSafe(db, SEPOLIA, safe)
    await renameSafe(db, SEPOLIA, safe.toLowerCase() as `0x${string}`, '  Treasury\u0007  fund ')
    let s = (await joinedSafes(db))[0]
    expect(s.name).toBe('Treasury fund')
    expect(accountLines(s, owner).name).toBe('Treasury fund')
    await renameSafe(db, SEPOLIA, safe, 'x'.repeat(80))
    expect((await joinedSafes(db))[0].name).toHaveLength(60)
    await renameSafe(db, SEPOLIA, safe, '   ')
    s = (await joinedSafes(db))[0]
    expect(s).not.toHaveProperty('name')
    expect(accountLines(s, owner).name).toBe('Safe')
  })

  it('a rename and a Safe joined at once both stay', async () => {
    const { db } = await freshDb()
    const [a, b] = [randAddress(), randAddress()]
    await addSafe(db, SEPOLIA, a)
    await Promise.all([renameSafe(db, SEPOLIA, a, 'Ops'), addSafe(db, SEPOLIA, b), updateSafe(db, SEPOLIA, a, { used: 5 })])
    const l = await joinedSafes(db)
    expect(l.map((s) => s.safe)).toEqual([getAddress(a), getAddress(b)])
    expect(l[0]).toMatchObject({ name: 'Ops', used: 5 })
  })

  it('a Safe not in the list is left alone', async () => {
    const { db } = await freshDb()
    await renameSafe(db, SEPOLIA, randAddress(), 'Nobody')
    expect(await joinedSafes(db)).toEqual([])
  })
})

describe('the menus', () => {
  it('the screen bar’s: Settings, Lock now while unlocked, Feedback; over a site’s request Feedback alone', () => {
    const words = (p: Parameters<typeof barActions>[0]) => barActions(p).map((k) => BAR_TEXTS[k])
    expect(words({ unlocked: true, request: false })).toEqual(['Settings', 'Lock now', 'Feedback'])
    expect(words({ unlocked: false, request: false })).toEqual(['Settings', 'Feedback'])
    expect(words({ unlocked: true, request: true })).toEqual(['Feedback'])
    expect(BAR_TEXTS.menu).toBe('Menu')
  })

  it('a Safe’s own: Rename, Copy address, View on the explorer, Hide from this list, in that order', () => {
    const labels = { rename: TEXTS.rename, copy: TEXTS.copy, explorer: TEXTS.explorer, hide: TEXTS.hide, show: TEXTS.show }
    expect(safeActions({ chain: SEPOLIA }).map((a) => labels[a])).toEqual(['Rename', 'Copy address', 'View on the explorer', 'Hide from this list'])
    expect(safeActions({ chain: SEPOLIA, hidden: true }).map((a) => labels[a])).toEqual(['Rename', 'Copy address', 'View on the explorer', 'Show again'])
    expect(TEXTS.options('Treasury')).toBe('Options for Treasury')
  })

  it('the explorer’s page of the Safe on its chain', () => {
    const safe = randAddress()
    expect(explorerUrl(SEPOLIA, safe)).toBe(`https://sepolia.etherscan.io/address/${safe}`)
    expect(explorerUrl(1, safe)).toBe(`https://etherscan.io/address/${safe}`)
  })
})
