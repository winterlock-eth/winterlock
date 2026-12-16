// The play page's states of an ENS name typed into Send's "To" (src/play/states.ts, send-name-*),
// against the play world's ENS (src/play/world.ts, FORWARD): each seeds a build of mainnets naming
// the play page's chain Ethereum, looks the name up as Send does (lib/ens.ts, ensAddress) and gives
// the line Send shows under "To" (screens/recipients.tsx, nameShown, nameFailure).

import { IDBFactory } from 'fake-indexeddb'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { NETWORKS_STAND_IN } from '../src/lib/account-networks'
import { openDb } from '../src/lib/db'
import { type TypedName, ensAddress, forgetTypedNames, nameChainOf, namesOn } from '../src/lib/ens'
import { STATES } from '../src/play/states'
import { CHAIN, DAVE, ENS_NAMES, WALLET, network, standIns } from '../src/play/world'
import { nameFailure, nameShown } from '../src/screens/recipients'

describe('play states: a name typed into “To”', () => {
  afterEach(() => {
    vi.unstubAllGlobals()
    NETWORKS_STAND_IN.length = 0
    forgetTypedNames()
  })

  /** The state, the name it types, what the lookup gives, and the line Send shows under "To". */
  const CASES: [string, string, Partial<TypedName>, string][] = [
    ['send-name-ens', 'dave.eth', { ok: true, address: DAVE, from: 'network' }, 'ENS: its address for Ethereum.'],
    ['send-name-offchain', 'carol.cb.id', { ok: false, why: 'offchain' }, 'carol.cb.id is kept offchain, and ENS gateways are switched off in Settings.'],
    ['send-name-expired', 'old.eth', { ok: false, why: 'expired' }, 'Expired name. Ask for their address.'],
  ]

  for (const [id, typed, want, line] of CASES)
    it(`${id}: ${typed} on Ethereum, “${line}”`, async () => {
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      const state = STATES.find((s) => s.id === id)!
      expect(state.route).toBe(`/safe/${CHAIN}/${WALLET}/send/pick/native`)
      expect(state.then).toBeTypeOf('function')
      await state.seed!(db, w)
      // Send takes names on the play page's chain, looked up for Ethereum
      expect([namesOn(CHAIN), nameChainOf(CHAIN)]).toEqual([true, 1])
      const got = await ensAddress(db, typed, CHAIN)
      expect(got).toMatchObject(want)
      expect(got.ok ? nameShown(got, 1).line : nameFailure(got, typed, 1)).toBe(line)
      if (got.ok) expect(nameShown(got, 1).name).toBe(typed)
      // the gateway asked only for a name kept offchain, and only while it is on
      if (id === 'send-name-offchain') expect(ENS_NAMES.fetched.filter((f) => f.url.includes('carol'))).toEqual([])
    })
})
