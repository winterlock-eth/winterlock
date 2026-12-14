// The Safe switcher's pieces: the chosen Safe (lib/current.ts) and a site moved to another Safe
// (lib/dapp-ext.ts). Its picture is the address picture (test/addr-pic.test.ts).

import { getAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import type { JoinedSafe } from '../src/lib/admin-join'
import { chooseSafe, currentSafe, watchChosen } from '../src/lib/current'
import { moveSite, sites } from '../src/lib/dapp-ext'
import { putSetting } from '../src/lib/db'
import { freshDb, randAddress } from './helpers'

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
