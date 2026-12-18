// The flat wallet's team Safes in our screens (screens/router.tsx): Adding a Safe's port (join.tsx,
// JoinPort) and a Safe's signers with each one's kind (owners.tsx), over the wallet's own reads
// (flat-owner.ts: readJoin, teamState) and its key grant (grantTeamKey: through the relayer where
// there is one, POST /flat/grant, else a direct local send). On the wallet's one network only
// (johba: a wallet's keys stay on its network).

import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { flatManagerSession } from '../core/flat-manager-client'
import { chainById } from '../lib/chains'
import { type ChainResult, findByRelayer, findByService, findOnChain } from '../lib/find-safes'
import { flatNetworkName } from '../lib/flat-networks'
import { type FlatAccount, type TeamOwner, connectFlat, grantTeamKey, readJoin, teamState } from '../lib/flat-owner'
import type { Core } from '../lib/keylog'
import { SAFE_SERVICE_ID, serviceOn } from '../lib/services'
import type { FoundSafe, JoinPort } from './join'
import { OwnersScreen, type SignerKinds } from './owners'

type Wallet = Pick<FlatAccount, 'owner' | 'safe'>

/** Each signer's kind by lower-case address, as the wallet's read classes it: a label, never a
 * check (johba's nit 3 on #307). `yours`: the wallet's own signer, verified by the read that gave
 * the list (teamState reads the member as readFlat does). */
export function kindsOf(owners: TeamOwner[], yours?: Address): SignerKinds {
  return Object.fromEntries(owners.map((o) => [o.address.toLowerCase(), { kind: o.kind, ...(yours && isAddressEqual(o.address, yours) ? { yours: true } : {}) }]))
}

/** The Safes the ways found on the wallet's network that list its signer now, each once, but its
 * own Safe. */
export function foundSafes(results: ChainResult[], wallet: Wallet): FoundSafe[] {
  const out: FoundSafe[] = []
  for (const r of results)
    for (const f of r.found) {
      if (!f.listed || f.solo || isAddressEqual(f.safe, wallet.safe) || out.some((o) => o.chain === r.chain.id && isAddressEqual(o.safe, f.safe))) continue
      out.push({ chain: r.chain.id, safe: f.safe, chains: [r.chain.id], threshold: f.threshold ?? 0, signers: f.owners?.length ?? 0 })
    }
  return out
}

/** Adding a Safe in the wallet on `chain`: the relayer's owners list, the chain's AddedOwner logs
 * and, where it runs and is switched on, Safe's service; each Safe read with the wallet's own
 * checks; the key granted with a manager session (`manager`, the worker's; a test's own). */
export function walletJoin(wallet: Wallet, chain: number, manager: () => Core & { end(): void } = flatManagerSession): JoinPort {
  const here = (c: number) => {
    if (c !== chain) throw new Error(`This wallet works on ${flatNetworkName(chain)} only.`)
  }
  return {
    chain,
    async find(env, step) {
      const config = [chainById(chain)]
      const service = !!config[0].service && (await serviceOn(env.db, SAFE_SERVICE_ID))
      const results = (
        await Promise.all([
          findByRelayer(env, wallet.owner, step, config),
          findOnChain(env, wallet.owner, step, config),
          service ? findByService(env, wallet.owner, step, config) : [],
        ])
      ).flat()
      const found = foundSafes(results, wallet)
      // nothing found, and no way answered: say why
      const errors = results.filter((r) => r.error)
      if (!found.length && errors.length === results.length && errors[0]) throw new Error(errors[0].error)
      return found
    },
    async read(_env, c, safe) {
      here(c)
      const r = await readJoin(await connectFlat(), getAddress(safe), wallet.owner)
      return { ...(r.refused ? { refused: r.refused } : {}), signer: r.signer, kinds: kindsOf(r.owners ?? []) }
    },
    async grant(env, c, safe, step) {
      here(c)
      const session = manager()
      try {
        await grantTeamKey(env, session, await connectFlat(), getAddress(safe), step)
      } finally {
        session.end()
      }
    },
  }
}

/** A Safe's signers and threshold in the wallet, read-only, each signer's kind from the wallet's
 * read: a team Safe's from teamState, its own Safe's its one signer. No quorum badge (johba's
 * answer 1 on #307). */
export function WalletOwners(props: { chain: number; safe: Address; wallet: Wallet }) {
  const { env } = useApp()
  const { owner } = props.wallet
  const own = isAddressEqual(props.safe, props.wallet.safe)
  const [kinds, setKinds] = useState<SignerKinds | undefined>(own ? kindsOf([{ address: owner, kind: 'winterlock' }], owner) : undefined)
  useEffect(() => {
    if (own) return
    let live = true
    connectFlat()
      .then((local) => teamState(env, local, props.safe))
      .then(
        (st) => live && setKinds(kindsOf(st.owners, st.owner)),
        () => {},
      )
    return () => {
      live = false
    }
  }, [props.chain, props.safe])
  return <OwnersScreen chain={props.chain} safe={props.safe} kinds={kinds} />
}
