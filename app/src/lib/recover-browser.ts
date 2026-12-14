// The same words can name two different signers. Resolve the public identity
// before returning any seed to setup. Never restore a device or a WOTS log here.
import { isAddress, isAddressEqual } from 'viem'
import { type AdminKeyRead, readAdminKey } from './admin'
import { readOwner, sameKey } from './admin-chain'
import { adminOwnerProxy, ctxFor, ownerCodeOf } from './chain'
import { enabledChains } from './chains'
import { type Derivation, DIRECT, EVM } from './derivation'
import type { Core } from './keylog'
import { soloSafe } from './solo'

export type Identity = AdminKeyRead & { derivation: Derivation }

export async function browserCandidates(session: Core): Promise<Identity[]> {
  const keys = await session.call<{ derivation: Derivation; info: Uint8Array }[]>('adminCandidates')
  const candidates = await Promise.all(keys.map(async k => ({ ...await readAdminKey(k.info), derivation: k.derivation })))
  if (candidates.length !== 2 || ![DIRECT, EVM].every(id => candidates.some(k => k.derivation === id && k.ownerMatches)))
    throw new Error('Could not verify both signer addresses. Check the wallet version.')
  return candidates
}

/** A reset remembers the signer. A paper record can also name its personal Safe.
 * Without either, only a unique deployed signer with the matching admin key counts. */
export async function recoverBrowser(
  candidates: Identity[], knownOwner: string | undefined, address: string,
  discover: (candidate: Identity) => Promise<boolean>,
): Promise<Identity> {
  const expected = knownOwner ?? address.trim()
  let matches: Identity[]
  if (expected) {
    if (!isAddress(expected)) throw new Error('Check the full Winterlock signer or wallet address, including 0x.')
    matches = candidates.filter(k => isAddressEqual(k.owner, expected) || (!knownOwner && isAddressEqual(soloSafe(k.owner), expected)))
  } else {
    const found = await Promise.all(candidates.map(discover))
    matches = candidates.filter((_, i) => found[i])
  }
  if (matches.length > 1) throw new Error('Both versions of these words match. Check your records and enter the full original signer address.')
  if (!matches.length) {
    if (expected) throw new Error('Neither version of these words matches the saved address. Check the words and the original signer address.')
    throw new Error('No matching signer found on the enabled networks. Enter your original Winterlock signer or personal wallet address.')
  }
  return matches[0]
}

/** No RPC call for a known address. Otherwise check both candidates on every
 * enabled chain. An incomplete search cannot establish a unique match. */
export async function deployedSigner(env: { db: IDBDatabase; core: Core }, key: Identity): Promise<boolean> {
  const proxy = adminOwnerProxy(await ownerCodeOf(env.core))
  const hits = await Promise.all(enabledChains().map(async chain => {
    const ctx = await ctxFor(env.db, chain.id)
    const block = await ctx.client.getBlockNumber({ cacheTime: 0 })
    const code = await ctx.client.getCode({ address: key.owner, blockNumber: block })
    if (!code || code === '0x') return false
    if (code.toLowerCase() !== proxy) throw new Error('Unexpected signer contract. Check your original signer address.')
    const state = await readOwner(ctx, env.core, key.owner, block)
    if (!sameKey(state.admin, key)) throw new Error('The admin key has changed. Use the current admin device to pair this browser.')
    return true
  }))
  return hits.some(Boolean)
}
