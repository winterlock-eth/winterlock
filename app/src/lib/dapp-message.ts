// Decode exactly what the site asks to sign. Account policy comes from the
// wallet, independently of storage, network access and the extension transport.
import { type Address, type Hex, getAddress, hashMessage, hashTypedData, hexToBytes, isAddress, isAddressEqual, isHex } from 'viem'
import { type Permit, permitOf } from './approvals'
import type { TypedData } from './erc7730'
import { CODE, RpcFail, printable } from './dapp-rpc'

// --- messages ---

/** A message as the panel shows it: text, bytes that aren't text, or typed data's fields. */
export interface MessageView {
  text?: string
  hex?: Hex
  typed?: { domain: [string, string][]; primaryType: string; message: string; permit?: Permit; data?: TypedData }
}

/** A dapp's text as the panel shows it: its lines kept, each line printable (lib/dapp.ts). */
function lines(s: string, limit = 4000): string {
  const out = s
    .split('\n')
    .map((l) => printable(l, limit))
    .join('\n')
  return out.length > limit ? `${out.slice(0, limit)}…` : out
}

/** Bytes as UTF-8 text, if they are text: valid UTF-8 with no control characters but line breaks and tabs. */
function asText(b: Uint8Array): string | undefined {
  let s: string
  try {
    s = new TextDecoder('utf-8', { fatal: true }).decode(b)
  } catch {
    return undefined
  }
  for (const ch of s) {
    const c = ch.codePointAt(0)!
    if ((c < 0x20 && c !== 0x0a && c !== 0x0d && c !== 0x09) || c === 0x7f) return undefined
  }
  return s
}

const isSafe = (v: unknown, safe: Address) => typeof v === 'string' && isAddress(v, { strict: false }) && isAddressEqual(v, safe)

/** personal_sign's message and its EIP-191 hash. The usual order is [message, address]; some dapps
 * send [address, message]. Hex is the message's bytes, as other wallets read it. */
export function personalMessage(ps: unknown[], safe: Address): { hash: Hex; view: MessageView } {
  let m: unknown
  if (isSafe(ps[1], safe)) m = ps[0]
  else if (isSafe(ps[0], safe) && ps.length > 1) m = ps[1]
  else throw new RpcFail(CODE.params, `personal_sign names ${printable(ps[1] ?? ps[0], 50)}, not this site’s Safe ${safe}`)
  if (typeof m !== 'string') throw new RpcFail(CODE.params, 'personal_sign’s message is not a string')
  if (isHex(m) && m.length % 2 === 0) {
    const text = asText(hexToBytes(m))
    return { hash: hashMessage({ raw: m }), view: text !== undefined ? { text: lines(text) } : { hex: m.toLowerCase() as Hex } }
  }
  return { hash: hashMessage(m), view: { text: lines(m) } }
}

/** eth_signTypedData_v4's typed data and its EIP-712 hash, for the site's chain only. */
export function typedMessage(ps: unknown[], safe: Address, chain: number): { hash: Hex; view: MessageView } {
  if (!isSafe(ps[0], safe)) throw new RpcFail(CODE.params, `eth_signTypedData_v4 names ${printable(ps[0], 50)}, not this site’s Safe ${safe}`)
  let td: any
  try {
    td = typeof ps[1] === 'string' ? JSON.parse(ps[1]) : ps[1]
  } catch {
    throw new RpcFail(CODE.params, 'the typed data is not JSON')
  }
  if (!td || typeof td !== 'object' || typeof td.primaryType !== 'string' || !td.types || typeof td.types !== 'object' || td.message === undefined) {
    throw new RpcFail(CODE.params, 'the typed data needs types, primaryType and message')
  }
  const domain = td.domain && typeof td.domain === 'object' ? td.domain : {}
  if (domain.chainId !== undefined && domain.chainId !== null) {
    let c: bigint
    try {
      c = BigInt(domain.chainId)
    } catch {
      throw new RpcFail(CODE.params, 'the typed data’s chainId is not a number')
    }
    if (c !== BigInt(chain)) throw new RpcFail(CODE.params, `the typed data is for chain ${c}, not ${chain}: refused`)
  }
  let hash: Hex
  try {
    hash = hashTypedData({ domain, types: td.types, primaryType: td.primaryType, message: td.message })
  } catch (e) {
    throw new RpcFail(CODE.params, `the typed data doesn’t hash as EIP-712 says: ${printable(e instanceof Error ? e.message.split('\n')[0] : e, 200)}`)
  }
  const fields: [string, string][] = []
  for (const k of ['name', 'version', 'chainId', 'verifyingContract', 'salt']) {
    if (domain[k] !== undefined) fields.push([k, printable(String(domain[k]), 100)])
  }
  const message = lines(JSON.stringify(td.message, (_k, v) => (typeof v === 'bigint' ? v.toString() : v), 2))
  const permit = permitOf({ domain, types: td.types, primaryType: td.primaryType, message: td.message })
  // `data`: as the site sent it, for its ERC-7730 reading (screens/readable.tsx)
  const data: TypedData = { domain, types: td.types, primaryType: td.primaryType, message: td.message }
  return { hash, view: { typed: { domain: fields, primaryType: printable(td.primaryType, 80), message, data, ...(permit ? { permit } : {}) } } }
}

/** What the checks found in a message request. */
export interface MessageCheck {
  /** why Winterlock doesn't sign it: the member can only close the request */
  refused?: string
  /** what the site hears with -32602 where it isn't "Winterlock doesn't sign this: {refused}": a
   * sentence for the site's developers */
  told?: string
  /** a personal_sign of 32 bytes, the length of a hash: a warning, and hold to sign */
  hashLike?: boolean
  /** the reason rests on what this browser knows (the member's accounts, hashes it signed or
   * holds), not on the request alone: the site hears only an ordinary rejection, so that asking
   * can't tell it which addresses and hashes are the member's */
  privately?: true
}

/** Typed data with these primary types is refused, whatever contract it names: in plain words, the
 * site's Safe as the member knows it, `it`: "your wallet" or "this Safe" (#94 point 2). */
const SAFE_TYPES: { [primaryType: string]: (it: string) => string } = {
  SafeTx: (it) =>
    `It is a Safe transaction in the form of a message (SafeTx). If ${it} is a signer of another Safe, this signature could approve a transaction of that Safe. Winterlock signs transactions only as transactions.`,
  SafeMessage: (it) => `It is a Safe’s own kind of message (SafeMessage). If ${it} is a signer of another Safe, this signature could count as that Safe’s signature of a message.`,
  SafeOp: (it) => `It is an operation of Safe’s 4337 module in the form of a message (SafeOp). If ${it} is a signer of another Safe, this signature could approve an operation of that Safe.`,
}

/** The refusal of typed data addressed to one of the member's own accounts (#81), in plain words.
 * `it`: the account as the member knows it ("your wallet", "this Safe", "your owner"), `whose` its
 * possessive; `address`: for an account other than the site's Safe, which the site knows already.
 * On the screen in data-testid="dapp-refusal-reason" (not the bar of requests refused before the
 * panel, data-testid="dapp-refused"). */
export const TEXTS = {
  ownAccount: (it: string, whose: string, address?: Address) =>
    `It names ${it}${address ? ` (${address})` : ''} as the contract that checks it (its verifyingContract). A signature on it could be used as ${whose} own approval, of a transaction for example. Winterlock gives such a signature only on its own screens, never to a site.`,
  /** the same refusal as the site hears it, for the site's Safe (-32602): for its developers */
  toSite: 'The typed data names the connected account as its verifyingContract. Winterlock doesn’t sign such data for a site.',
}

/** The site's own Safe, then the member's other accounts, as the refusal names them. */
const SITE_SAFE = { wallet: ['your wallet', 'your wallet’s'], safe: ['this Safe', 'this Safe’s'] } as const
const OTHER_ACCOUNT: Record<'owner' | 'wallet' | 'joined', readonly [string, string]> = {
  owner: ['your Winterlock signer contract', 'your Winterlock signer contract’s'],
  wallet: ['your Winterlock Wallet', 'your Winterlock Wallet’s'],
  joined: ['one of your Safes', 'that Safe’s'],
}

export type MessageAccounts = { accounts: [Address, 'site' | keyof typeof OTHER_ACCOUNT][]; wallet: boolean }

/** What the checks found in typed data: refused, and whether the reason is the site's to hear. */
export function checkTypedAccounts({ accounts, wallet }: MessageAccounts, td: { primaryType: string; domain?: { verifyingContract?: unknown } }): MessageCheck | null {
  const safeType = Object.hasOwn(SAFE_TYPES, td.primaryType) ? SAFE_TYPES[td.primaryType] : undefined
  if (safeType) return { refused: safeType(SITE_SAFE[wallet ? 'wallet' : 'safe'][0]) }
  const vc = td.domain?.verifyingContract
  if (typeof vc !== 'string' || !isAddress(vc, { strict: false })) return null
  const own = accounts.find(([a]) => isAddressEqual(a, vc))
  if (!own) return null
  // the site's own Safe: the site knows it, and hears why
  if (own[1] === 'site') {
    const [it, whose] = SITE_SAFE[wallet ? 'wallet' : 'safe']
    return { refused: TEXTS.ownAccount(it, whose), told: TEXTS.toSite }
  }
  const [it, whose] = OTHER_ACCOUNT[own[1]]
  return { refused: TEXTS.ownAccount(it, whose, getAddress(vc)), privately: true }
}

/** personal_sign's message as bytes, read as personalMessage (lib/dapp-ext.ts) reads it, after it
 * has checked the parameters: hex is the bytes, anything else UTF-8 text. */
export function personalBytes(ps: unknown[], safe: Address): Uint8Array {
  const named = (v: unknown) => typeof v === 'string' && isAddress(v, { strict: false }) && isAddressEqual(v, safe)
  const m = String(named(ps[1]) ? ps[0] : ps[1])
  return isHex(m) && m.length % 2 === 0 ? hexToBytes(m) : new TextEncoder().encode(m)
}
