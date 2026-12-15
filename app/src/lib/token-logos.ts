// A token's logo (design/README.md, "Token logos"): a file in the design copy's token-logos/, named
// by its chain and contract address in lowercase, <chain>-<address>.svg, or <chain>-native.svg for
// the chain's own coin; picked by chain and address, never by symbol. A token without a file has no
// logo: its row shows its letter disc.

import type { Address } from 'viem'

/** Each logo's URL, by its file's name without .svg ("1-native", "1-0xa0b8…"). */
const LOGOS: Record<string, string> = Object.fromEntries(
  Object.entries(import.meta.glob<string>('../../../design/token-logos/*.svg', { eager: true, query: '?url', import: 'default' })).map(([path, url]) => [
    path.slice(path.lastIndexOf('/') + 1, -'.svg'.length),
    url,
  ]),
)

/** The logos drawn with no coin of their own (ETH's diamond, Tether's mark, DAI's D), which stand on
 * a disc on night (.token-row__logo--disc), as token-logos/NOTICE lists them. */
export const ON_DISC: ReadonlySet<string> = new Set([
  '1-native',
  '10-native',
  '42161-native',
  '1-0xdac17f958d2ee523a2206206994597c13d831ec7',
  '10-0x94b008aa00579c1307b0ef2c499ad98a8ce58e58',
  '42161-0xfd086bc7cd5c481dcc9c85ebe478a1c0b69fcbb9',
  '1-0x6b175474e89094c44da98b954eedeac495271d0f',
  '10-0xda10009cbd5d07dd0cecc66161fc93d7c9000da1',
  '42161-0xda10009cbd5d07dd0cecc66161fc93d7c9000da1',
])

/** The play page's stand-ins for a mainnet's tokens (src/play/world.ts, pricedAsMainnet): a stand-in's
 * name ("11155111-0x…") to the logo it stands in for ("1-0xdac1…"). Empty outside the play page. */
export const STAND_IN_LOGOS: Record<string, string> = {}

/** The logo of `token` on `chain` (null: the chain's own coin): its URL, and whether it stands on a
 * disc; null for a token with none. */
export function tokenLogo(chain: number, token: Address | null): { src: string; disc: boolean } | null {
  const own = `${chain}-${token ? token.toLowerCase() : 'native'}`
  const name = STAND_IN_LOGOS[own] ?? own
  return LOGOS[name] ? { src: LOGOS[name], disc: ON_DISC.has(name) } : null
}
