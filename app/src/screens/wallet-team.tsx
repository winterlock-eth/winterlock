// The flat wallet's team Safes in our screens (screens/router.tsx): Adding a Safe's port (join.tsx,
// JoinPort) and a Safe's signers with each one's kind (owners.tsx), over the wallet's own reads
// (flat-owner.ts: readJoin, teamState) and its key grant (grantTeamKey: through the relayer where
// there is one, POST /flat/grant, else a direct local send); and what waits for the wallet's
// signer in each, counted as Home's block counts it (lib/flows.ts, queue: each approval as the Safe
// counts it, lib/confirmations.ts), for the switcher's count badge and Adding a Safe's end. On the
// wallet's one network only (johba: a wallet's keys stay on its network).

import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { flatManagerSession } from '../core/flat-manager-client'
import { readCtx } from '../lib/account-networks'
import { pendingGroups } from '../lib/activity'
import { safeState } from '../lib/chain'
import { chainById } from '../lib/chains'
import { type ChainResult, findByRelayer, findByService, findOnChain } from '../lib/find-safes'
import { flatNetworkName } from '../lib/flat-networks'
import { type FlatAccount, type TeamOwner, connectFlat, grantTeamKey, readJoin, teamState } from '../lib/flat-owner'
import { type Env, isOwnerOf, queue } from '../lib/flows'
import type { Core } from '../lib/keylog'
import { hiddenHashes } from '../lib/queue-hidden'
import { splitHidden } from '../lib/queue-view'
import { joinedSafes } from '../lib/safe-list'
import { SAFE_SERVICE_ID, serviceOn } from '../lib/services'
import { waitingKey } from '../lib/waiting-badge'
import type { FoundSafe, JoinPort } from './join'
import { OwnersScreen, type SignerKinds } from './owners'

type Wallet = Pick<FlatAccount, 'owner' | 'safe' | 'holder' | 'joined'>

/** Adding a Safe where the phone holds the keys. */
export const PHONE_ALONE = 'A wallet with its keys on a phone can’t sign for a shared Safe yet.'
/** And in a browser that joined the wallet, without its words. */
export const JOINED_ALONE = 'A browser that joined a wallet can’t sign for a shared Safe yet.'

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

/** What waits for `owner`'s signature in the Safe `safe` on `chain`, as Home's block counts "to
 * sign" (lib/activity.ts, pendingGroups): the queues' transactions from the Safe's nonce on, each
 * approval counted as the Safe counts it (lib/flows.ts, queue), but those hidden in this browser
 * (lib/queue-view.ts, splitHidden). */
export async function waitsForYou(env: Env, owner: Address, chain: number, safe: Address): Promise<number> {
  const { nonce } = await safeState(await readCtx(env.db, chain), safe)
  const [{ items, state }, hidden] = await Promise.all([queue(env, { owner }, chain, safe, nonce), hiddenHashes(env.db, chain, safe)])
  return pendingGroups(splitHidden(items, hidden).shown, state.threshold, isOwnerOf(state.owners, owner)).toSign.length
}

/** How long the switcher's counts are kept before they are read again: it asks on each screen and
 * each opening, and a read of a Safe's queues checks each of its approvals on chain. */
const WAITS_KEPT_MS = 30_000

type WaitsReader = (db: IDBDatabase) => Promise<ReadonlyMap<string, number>>
type KeptCounts = WeakMap<IDBDatabase, { at: number; counts: Promise<ReadonlyMap<string, number>> }>

/** The last reader walletWaits made, with its counts: the same one while the wallet and its network
 * stay. */
let lastReader: { env: Env; key: string; read: WaitsReader; kept: KeptCounts } | null = null

/** Reads the switcher's counts afresh at its next ask: after this browser signed or proposed, so
 * its count doesn't lag for WAITS_KEPT_MS. */
export function forgetWaits(db: IDBDatabase) {
  lastReader?.kept.delete(db)
}

/** The switcher's count badge in the wallet (switcher.tsx, WaitsForYouContext), by waitingKey: what
 * waits for the wallet's signer in each team Safe it lists on its network, not hidden from the list
 * (waitsForYou), read at most every WAITS_KEPT_MS for each database. Its own Safe has nothing to
 * sign: a payment of its waits to be included, on Home's block. A Safe whose read fails counts
 * nothing. One reader for a wallet on a network, made again when either changes, with counts of its
 * own. */
export function walletWaits(env: Env, wallet: Wallet, chain: number): WaitsReader {
  const key = `${chain}:${wallet.owner}:${wallet.safe}`.toLowerCase()
  if (lastReader?.env === env && lastReader.key === key) return lastReader.read
  const kept: KeptCounts = new WeakMap()
  const read: WaitsReader = async (db) => {
    const last = kept.get(db)
    if (last && Date.now() - last.at < WAITS_KEPT_MS) return last.counts
    const counts = (async () => {
      const team = (await joinedSafes(db)).filter((s) => s.chain === chain && !s.hidden && !isAddressEqual(s.safe, wallet.safe))
      const n = await Promise.all(team.map((s) => waitsForYou(env, wallet.owner, chain, s.safe).catch(() => 0)))
      return new Map(team.flatMap((s, i) => (n[i] > 0 ? [[waitingKey(chain, s.safe), n[i]] as const] : [])))
    })()
    kept.set(db, { at: Date.now(), counts })
    return counts
  }
  lastReader = { env, key, read, kept }
  return read
}

/** Adding a Safe in the wallet on `chain`: the relayer's owners list, the chain's AddedOwner logs
 * and, where it runs and is switched on, Safe's service; each Safe read with the wallet's own
 * checks; the key granted with a manager session (`manager`, the worker's; a test's own); what
 * waits for the wallet's signature at the end (waitsForYou). */
export function walletJoin(wallet: Wallet, chain: number, manager: () => Core & { end(): void } = flatManagerSession): JoinPort {
  const here = (c: number) => {
    if (wallet.holder) throw new Error(PHONE_ALONE)
    if (wallet.joined) throw new Error(JOINED_ALONE)
    if (c !== chain) throw new Error(`This wallet works on ${flatNetworkName(chain)} only.`)
  }
  return {
    chain,
    async find(env, step) {
      here(chain)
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
    async waits(env, c, safe) {
      here(c)
      return waitsForYou(env, wallet.owner, c, getAddress(safe))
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
