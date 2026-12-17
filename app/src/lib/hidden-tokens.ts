// Tokens kept out of Home's list (#171): those the member hides, per account and chain, and those
// that look like spam, each under a fold of its own at the end of the list ("Hidden tokens",
// "Other tokens"), every row there opening the token's page, where "Show this token" brings it
// back. A hidden token the account holds none of is under "Hidden tokens" at 0 where the app names
// it without a read (namedTokens), as the rows at 0 of a wallet that holds nothing, so a token
// hidden from one of those rows has its way back too. Neither fold counts in the balance in
// dollars or its change (countedAssets), and Send's list leaves them out (lib/held-tokens.ts,
// knownHoldings). ETH can't be hidden: it isn't a token here.
//
// Looks like spam: a token the chain doesn't price and the app doesn't know on the chain (its WETH,
// its registry's tokens, the tokens it prices: lib/held-tokens.ts, knownTokensIn), so one listed only
// because this browser saw the account deal with it, that shows at least one of these signs, each
// read from what the list reads anyway, with no request of its own (spamSigns):
//   - symbol: its contract's symbol isn't plain text by symbolOf's rule (lib/prices.ts: printable
//     ASCII, 1 to 16 characters), so it holds a letter of another alphabet that can pass for a Latin
//     one, an invisible or control character, or is a sentence; the screens show it as "tokens"
//   - link: its symbol holds a link or a domain, or the word "claim" or "visit", as airdrops that
//     send people to a site do
//   - decimals: it has none (0 decimals), as tokens sent by the thousand to look like NFTs do
//   - copy: its symbol is that of an original (originals): the chain's ETH, a token the app names
//     on the chain (namedTokens: the tokens it prices, its WETH, the relayer's USDC, on a test
//     network its only USDC) or one its ERC-7730 registry names with a ticker (uniBTC, WCT:
//     lib/held-tokens.ts, registryTickers), at another address, in any case and but for any sign
//     that isn't a letter or a digit ("USDC", "usdc", "U.S.D.C", "USDC/", "$USDC"), as a contract
//     made to pass for USDC answers; a bridged token's own letters keep it apart ("USDC.e",
//     "USDT0"), but a bridged token that answers the same symbol doesn't (Arbitrum One's and OP
//     Mainnet's bridged USDC answer "USDC") and is under the fold till the member shows it
// A token's name, its supply and the transfers that brought it are not read for this.
// The member's choice wins: a token they showed stays in the list, one they hid leaves it.
//
// Kept in the settings store, never sent anywhere:
//   hiddenTokens:<chain>:<account in lower case>   { hidden, shown }: the tokens' addresses

import { type Address, getAddress } from 'viem'
import { putSetting, setting } from './db'
import type { Held } from './held-tokens'
import { type Asset, WETH, coinOf, pricedTokens } from './prices'
import { lastUsdc } from './relayer'

export interface TokenChoice {
  /** the tokens the member hid: out of Home's list, under "Hidden tokens" */
  hidden: Address[]
  /** the tokens the member showed: in Home's list, even if they look like spam */
  shown: Address[]
}

/** Where Home lists a token: in its list, or under one of its two folds. */
export type Place = 'main' | 'hidden' | 'other'

/** What makes a token look like spam (spamSigns). */
export type SpamSign = 'symbol' | 'link' | 'decimals' | 'copy'

export const NO_CHOICE: TokenChoice = { hidden: [], shown: [] }

const keyOf = (chain: number, account: string) => `hiddenTokens:${chain}:${account.toLowerCase()}`

/** Whether `token` is in `list`, in any case. */
export const isIn = (list: readonly Address[], token: Address | null | undefined): boolean => !!token && list.some((t) => t.toLowerCase() === token.toLowerCase())

/** What the member chose for `account`'s tokens on `chain`. */
export async function tokenChoice(db: IDBDatabase, chain: number, account: string): Promise<TokenChoice> {
  const c = await setting<Partial<TokenChoice>>(db, keyOf(chain, account))
  return { hidden: c?.hidden ?? [], shown: c?.shown ?? [] }
}

async function choose(db: IDBDatabase, chain: number, account: string, token: Address, hide: boolean): Promise<TokenChoice> {
  const c = await tokenChoice(db, chain, account)
  const t = getAddress(token)
  const without = (l: Address[]) => l.filter((x) => x.toLowerCase() !== t.toLowerCase())
  const next = hide ? { hidden: [...without(c.hidden), t], shown: without(c.shown) } : { hidden: without(c.hidden), shown: [...without(c.shown), t] }
  await putSetting(db, keyOf(chain, account), next)
  return next
}

/** Hides `token` from `account`'s list on `chain`; the choice as it is now. */
export const hideToken = (db: IDBDatabase, chain: number, account: string, token: Address) => choose(db, chain, account, token, true)

/** Shows `token` in `account`'s list on `chain`, hidden or looking like spam; the choice as it is now. */
export const showToken = (db: IDBDatabase, chain: number, account: string, token: Address) => choose(db, chain, account, token, false)

/** A link, a domain or the words of an airdrop that sends people to a site. */
const LINK = /https?:|www\.|t\.me\/|claim|visit|[a-z0-9]\.(?:com|net|org|io|xyz|app|finance|fi|co|me|gg|cc|info|site|online|top|vip|pro|live|link|club|ws|to|ly|tk|ml|ga|cf|gq|ru|cn|eth|lol|fun|bet|cash|money|gift|win)\b/i

/** The tokens the app names on `chain` without a read, with their symbols and decimals: those the
 * chain prices, its WETH and the relayer's USDC (`usdc`), each once. */
export function namedTokens(chain: number, usdc: Address | null = null): { token: Address; symbol: string; decimals: number }[] {
  const all = [
    ...pricedTokens(chain).flatMap((t) => (t.token ? [{ token: t.token, symbol: t.symbol, decimals: t.decimals }] : [])),
    ...(WETH[chain] ? [{ token: WETH[chain], symbol: 'WETH', decimals: 18 }] : []),
    ...(usdc ? [{ token: usdc, symbol: 'USDC', decimals: 6 }] : []),
  ]
  return all.filter((t, i) => all.findIndex((u) => u.token.toLowerCase() === t.token.toLowerCase()) === i)
}

/** A token whose symbol a spam token may copy (the copy sign): its address, null for the chain's
 * ETH, and its symbol. */
export interface Original {
  token: Address | null
  symbol: string
}

/** The originals on `chain` (the copy sign): its ETH, the tokens the app names there (namedTokens,
 * with the relayer's USDC, `usdc`, or where none is given as the relayer's terms are unavailable,
 * the one its last terms read named, lib/relayer.ts, lastUsdc), and `registry`, the tokens its
 * ERC-7730 registry names with a ticker (lib/held-tokens.ts, registryTickers). */
export function originals(chain: number, usdc: Address | null = null, registry: readonly Original[] = []): Original[] {
  return [{ token: null, symbol: 'ETH' }, ...namedTokens(chain, usdc ?? lastUsdc(chain)), ...registry]
}

/** A symbol as another is matched against it: in lower case, its letters and digits only. */
const folded = (symbol: string) => symbol.toLowerCase().replace(/[^a-z0-9]/g, '')

/** Whether `h`'s symbol is, folded, that of one of `of` (originals) at another address. */
function isCopy(h: Pick<Held, 'token' | 'symbol'>, of: readonly Original[]): boolean {
  const s = folded(h.symbol)
  return of.some((t) => folded(t.symbol) === s && t.token?.toLowerCase() !== h.token.toLowerCase())
}

/** The signs that a token on `chain` looks like spam, from what Home reads of it anyway (the file's
 * head); `of`, the originals its symbol may copy (without the relayer's USDC and the registry's
 * tickers where not given). */
export function spamSigns(chain: number, h: Pick<Held, 'token' | 'symbol' | 'decimals' | 'own'>, of: readonly Original[] = originals(chain)): SpamSign[] {
  const signs: SpamSign[] = []
  if (h.own !== undefined) signs.push('symbol')
  if (LINK.test(h.own ?? h.symbol)) signs.push('link')
  if (h.decimals === 0) signs.push('decimals')
  if (isCopy(h, of)) signs.push('copy')
  return signs
}

/** Where Home lists `h` on `chain`: hidden where the member hid it; in the list where they showed
 * it, where the chain prices it or the app knows it (`known`, lib/held-tokens.ts, knownTokensIn);
 * else under "Other tokens" where it looks like spam, its symbol matched against `of` (spamSigns). */
export function placeOf(chain: number, h: Held, known: readonly Address[], choice: TokenChoice, of: readonly Original[] = originals(chain)): Place {
  if (isIn(choice.hidden, h.token)) return 'hidden'
  if (isIn(choice.shown, h.token) || isIn(known, h.token) || coinOf(chain, h.token)) return 'main'
  return spamSigns(chain, h, of).length ? 'other' : 'main'
}

/** `held` by where Home lists each (placeOf), each in the order given. */
export function sortHeld(chain: number, held: Held[], known: readonly Address[], choice: TokenChoice, of: readonly Original[] = originals(chain)): Record<Place, Held[]> {
  const out: Record<Place, Held[]> = { main: [], hidden: [], other: [] }
  for (const h of held) out[placeOf(chain, h, known, choice, of)].push(h)
  return out
}

/** What the balance in dollars and its change count: ETH, the relayer's USDC unless it is hidden,
 * and the tokens in Home's list (`main`); hidden ones and other ones not. */
export function countedAssets(eth: bigint, usdc: bigint | null, usdcToken: Address | null, main: Held[], choice: TokenChoice): Asset[] {
  return [
    { token: null, symbol: 'ETH', decimals: 18, balance: eth },
    ...(usdc && usdcToken && !isIn(choice.hidden, usdcToken) ? [{ token: usdcToken, symbol: 'USDC', decimals: 6, balance: usdc }] : []),
    ...main,
  ]
}
