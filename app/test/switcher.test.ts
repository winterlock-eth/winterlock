// The Safe switcher's pieces: the screens it stands on (lib/account-menu.ts), the chosen Safe
// (lib/current.ts), a site moved to another Safe (lib/dapp-ext.ts), and the list of Safes telling
// those watching it of a change, a rename among them (lib/admin-join.ts, #145). Its picture is the
// address picture (test/addr-pic.test.ts).

import { getAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import { renameSafe, switcherShown } from '../src/lib/account-menu'
import { type JoinedSafe, addSafe, joinedSafes, updateSafe, watchSafes } from '../src/lib/admin-join'
import { chooseSafe, currentSafe, watchChosen } from '../src/lib/current'
import { moveSite, sites } from '../src/lib/dapp-ext'
import { putSetting } from '../src/lib/db'
import { STATES } from '../src/play/states'
import { freshDb, randAddress } from './helpers'

describe('where the switcher stands', () => {
  it('under the bar on every screen but a site’s request, the join screens, where a Safe is added, not chosen, and a token’s page', () => {
    const join = (route: string) => route === '/join' || route.startsWith('/join/')
    const token = (route: string) => /^\/safe\/[^/]+\/[^/]+\/token\//.test(route)
    for (const s of STATES) expect(switcherShown(`#${s.route}`), s.id).toBe(!join(s.route) && !token(s.route) && s.route !== '/dapp')
    // the play page's token pages: a detail of the account its home has chosen
    expect(STATES.filter((s) => token(s.route)).map((s) => s.id)).toEqual(expect.arrayContaining(['token-usdc', 'token-eth', 'token-unpriced']))
    // the play page's join screens: a team Safe's (its check, its ask, reading and failed), the
    // setup's last step and the keys for the member's own wallet
    expect(STATES.filter((s) => join(s.route)).map((s) => s.id)).toEqual(
      expect.arrayContaining(['safe-check', 'join-replace', 'join-replace-two', 'join-add', 'join-reading', 'join-check-failed', 'join-first', 'join-wallet']),
    )
    const safe = randAddress()
    for (const hash of ['#/dapp', '#/join', '#/join/first', `#/join/${safe}`, `#/join/${safe}/11155111`, `#/safe/11155111/${safe}/token/native`, `#/safe/1/${safe}/token/${randAddress()}`]) expect(switcherShown(hash), hash).toBe(false)
    // Send with a token chosen is no token's page
    for (const hash of ['', '#/', `#/safe/11155111/${safe}`, `#/safe/11155111/${safe}/send/token/native`, `#/safe/11155111/${safe}/activity`, '#/owner', '#/settings', '#/joined']) expect(switcherShown(hash), hash).toBe(true)
  })
})

describe('the chosen Safe', () => {
  const joined = (n: number): JoinedSafe[] => Array.from({ length: n }, (_, i) => ({ chain: 11155111, safe: randAddress(), at: i }))

  it('none without a Safe; the first Safe until one is chosen', async () => {
    const { db } = await freshDb()
    expect(await currentSafe(db, [])).toBeNull()
    const l = joined(2)
    expect(await currentSafe(db, l)).toEqual({ chain: 11155111, safe: getAddress(l[0].safe) })
  })

  it('the one chosen last, while it is among the Safes; those watching are told once', async () => {
    const { db } = await freshDb()
    const l = joined(3)
    const told: string[] = []
    const stop = watchChosen((c) => told.push(c.safe))
    await chooseSafe(db, 11155111, l[2].safe)
    await chooseSafe(db, 11155111, l[2].safe.toLowerCase() as `0x${string}`)
    stop()
    expect(told).toEqual([getAddress(l[2].safe)])
    expect((await currentSafe(db, l))?.safe).toBe(getAddress(l[2].safe))
    // a Safe no longer among them (left, or another profile's): the first again
    expect((await currentSafe(db, l.slice(0, 2)))?.safe).toBe(getAddress(l[0].safe))
  })
})

describe('the list of Safes, watched (#145)', () => {
  it('tells those watching once a change is written, the new name in the list by then; not for a Safe not in it; no more once stopped', async () => {
    const { db } = await freshDb()
    const safe = randAddress()
    const seen: (string | undefined)[] = []
    const stop = watchSafes(() => void joinedSafes(db).then((l) => seen.push(l[0]?.name)))
    await addSafe(db, 11155111, safe)
    await renameSafe(db, 11155111, safe, 'Treasury')
    await updateSafe(db, 11155111, randAddress(), { name: 'Not in the list' })
    await chooseSafe(db, 11155111, safe)
    await joinedSafes(db)
    expect(seen).toEqual([undefined, 'Treasury', 'Treasury'])
    stop()
    await renameSafe(db, 11155111, safe, 'Ops')
    await joinedSafes(db)
    expect(seen).toHaveLength(3)
  })
})

describe('a site moved to another Safe', () => {
  it('sees that Safe from then on; a site not connected is refused', async () => {
    const { db } = await freshDb()
    const a = randAddress()
    const b = randAddress()
    await putSetting(db, 'dappSites', [
      { origin: 'https://one.example', chain: 11155111, safe: a, at: 1 },
      { origin: 'https://two.example', chain: 11155111, safe: a, at: 1 },
    ])
    await moveSite(db, 'https://one.example', 11155111, b)
    const s = await sites(db)
    expect(s.find((x) => x.origin === 'https://one.example')?.safe).toBe(getAddress(b))
    expect(s.find((x) => x.origin === 'https://two.example')?.safe).toBe(a)
    await expect(moveSite(db, 'https://three.example', 11155111, b)).rejects.toThrow(/isn’t connected/)
  })
})
