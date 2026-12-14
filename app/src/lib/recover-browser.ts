// The same words can name two different signers. Resolve the public identity
// before returning any seed to setup. Never restore a device or a WOTS log here.
import { type Address, isAddress, isAddressEqual } from 'viem'
import { type AdminKeyRead, readAdminKey } from './admin'
import { readOwner, sameKey } from './admin-chain'
import { adminOwnerProxy, ctxFor, ownerCodeOf } from './chain'
import { enabledChains } from './chains'
import { type Derivation, DIRECT, EVM } from './derivation'
import type { Core } from './keylog'
import { emptyRows, pricedTokens } from './prices'
import { ERC20_ABI } from './safe'
import { soloSafe } from './solo'

export type Identity = AdminKeyRead & { derivation: Derivation }

export async function browserCandidates(session: Core): Promise<Identity[]> {
  const keys = await session.call<{ derivation: Derivation; info: Uint8Array }[]>('adminCandidates')
  const candidates = await Promise.all(keys.map(async k => ({ ...await readAdminKey(k.info), derivation: k.derivation })))
  if (candidates.length !== 2 || ![DIRECT, EVM].every(id => candidates.some(k => k.derivation === id && k.ownerMatches)))
    throw new Error('Could not verify both signer addresses. Check the wallet version.')
  return candidates
}

/** A reset always binds the original signer. Otherwise accept a trusted full
 * signer or personal wallet address. A team Safe cannot identify one signer. */
export function recoverBrowser(candidates: Identity[], knownOwner: string | undefined, address: string): Identity {
  const expected = knownOwner ?? address.trim()
  if (!isAddress(expected)) throw new Error('Check the full Winterlock signer or wallet address, including 0x.')
  const matches = candidates.filter(k => isAddressEqual(k.owner, expected) || (!knownOwner && isAddressEqual(soloSafe(k.owner), expected)))
  if (matches.length > 1) throw new Error('Both versions match. Check your records and enter the full original signer address.')
  if (!matches.length) throw new Error('Neither version of these words matches the saved address. Check the words and the original signer address.')
  return matches[0]
}

interface Asset {
  token: Address | null
  symbol: string
  decimals: number
}

// Only the app’s built-in assets. No price service or relayer receives either
// address. On Sepolia include Circle USDC, also in the local test chain.
export function recoveryAssets(chain: number): Asset[] {
  const assets = pricedTokens(chain)
  if (assets.length) return assets
  const usdc = chain === 11155111 ? '0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238' : null
  return [{ token: null, symbol: 'ETH', decimals: 18 }, ...emptyRows(chain, usdc)]
}

export interface WalletCheck {
  key: Identity
  deployed: boolean
  incomplete: boolean
  balances: { chain: string; symbol: string; decimals: number; amount: bigint }[]
}

/** A balance is a clue, never authorization. Only offer a shortcut to review a
 * single hit. Ambiguous and empty searches need independent address evidence. */
export function singleHit(checks: WalletCheck[]): WalletCheck | undefined {
  if (checks.some(c => c.incomplete)) return undefined
  const hits = checks.filter(c => c.deployed || c.balances.some(b => b.amount > 0n))
  return hits.length === 1 ? hits[0] : undefined
}

/** Read both candidates at the same block on each chain. Funds can arrive at
 * the predicted Safe before either the signer or Safe has code. */
export async function inspectWallets(env: { db: IDBDatabase; core: Core }, keys: Identity[]): Promise<WalletCheck[]> {
  const proxy = adminOwnerProxy(await ownerCodeOf(env.core))
  const snapshots = await Promise.all(enabledChains().map(async chain => {
    const ctx = await ctxFor(env.db, chain.id)
    const block = await ctx.client.getBlockNumber({ cacheTime: 0 }).catch(() => null)
    return { ctx, block, chain }
  }))
  return Promise.all(keys.map(async key => {
    const wallet = soloSafe(key.owner)
    const results = await Promise.all(snapshots.map(async ({ ctx, block, chain }) => {
      if (block === null) return { deployed: false, incomplete: true, balances: [] }
      const code = await ctx.client.getCode({ address: key.owner, blockNumber: block }).catch(() => null)
      const deployed = !!code && code !== '0x'
      if (deployed) {
        if (code.toLowerCase() !== proxy) throw new Error('Unexpected signer contract. Check your original signer address.')
        const state = await readOwner(ctx, env.core, key.owner, block)
        if (!sameKey(state.admin, key)) throw new Error('The admin key has changed. Use the current admin device to pair this browser.')
      }
      const readings = await Promise.all(recoveryAssets(chain.id).map(async ({ token, symbol, decimals }) => {
        const amount = await (token
          ? ctx.client.readContract({ address: token, abi: ERC20_ABI, functionName: 'balanceOf', args: [wallet], blockNumber: block })
          : ctx.client.getBalance({ address: wallet, blockNumber: block })).catch(() => null)
        return amount === null ? null : { chain: chain.name, symbol, decimals, amount }
      }))
      const balances = readings.filter(b => b !== null).filter(b => b.amount > 0n)
      return { deployed, incomplete: code === null || readings.includes(null), balances }
    }))
    // A partial search must never make an ambiguous result look unique.
    return {
      key,
      deployed: results.some(r => r.deployed),
      incomplete: !results.length || results.some(r => r.incomplete),
      balances: results.flatMap(r => r.balances),
    }
  }))
}
