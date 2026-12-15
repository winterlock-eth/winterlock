/** EIP-1193's codes (4001 rejected, 4200 unsupported, 4902 unknown chain), WalletConnect's (5100
 * unsupported chains, 5104 unsupported namespace), EIP-5792's (5700, 5730) and JSON-RPC's. */
export const CODE = {
  rejected: 4001,
  unsupported: 4200,
  unknownChain: 4902,
  chains: 5100,
  namespace: 5104,
  capability: 5700,
  unknownBundle: 5730,
  params: -32602,
  failed: -32000,
  internal: -32603,
}

/** What a site or dapp hears when the member rejects its request: EIP-1193's own words for 4001
 * (#81). "Member" is Winterlock's word, not the site's. */
export const USER_REJECTED = 'The user rejected the request.'

/** An error for the dapp; `data` as an RPC gave it (a revert's data, say). */
export class RpcFail extends Error {
  constructor(
    readonly code: number,
    message: string,
    readonly data?: unknown,
  ) {
    super(message)
  }
}

// --- the dapp's strings ---

// control characters, bidi overrides and isolates, zero-width characters: never shown raw
// (messages.py's printable). Code points, not escapes, so the source stays ASCII.
const HIDDEN: [number, number][] = [
  [0x00, 0x1f],
  [0x7f, 0x9f],
  [0x061c, 0x061c],
  [0x200b, 0x200f],
  [0x202a, 0x202e],
  [0x2060, 0x2069],
  [0xfeff, 0xfeff],
]

/** A dapp's string as the app shows it: hidden characters as a visible mark, cut at `limit`. */
export function printable(v: unknown, limit = 120): string {
  const s = typeof v === 'string' ? v : v == null ? '' : String(v)
  let out = ''
  for (const ch of s) {
    const c = ch.codePointAt(0)!
    out += HIDDEN.some(([a, b]) => c >= a && c <= b) ? '·' : ch
    if (out.length >= limit) return `${out.slice(0, limit)}…`
  }
  return out
}
