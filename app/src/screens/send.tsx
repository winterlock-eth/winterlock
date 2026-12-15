import type { Address } from 'viem'
import type { Transfer } from '../lib/flows'
import { parseUnits } from '../lib/safe'
import type { TokenInfo } from '../lib/balance-changes'
import type { RelayedView } from '../lib/relayer'

// Use the very same decimals to interpret the input and to show what will be signed (#137).
// The review and the receipt never consult the form's changing token label.
type SendReview = Transfer & { decimals: number; unit: string }

type TokenHint = { chain: number; text: string; info: TokenInfo }

// Ignore a previous selection immediately, even before the next effect runs.
export function hintFor(label: TokenHint | null, chain: number, text: string) {
  return label?.chain === chain && label.text === text ? label.info : null
}

function tokenUnit(symbol?: string) {
  const name = symbol?.trim()
  return name && name.toUpperCase() !== 'ETH' && !/\p{C}/u.test(name) ? name : 'tokens'
}

export function reviewTransfer(to: Address, amount: string, token: Address | null, info: TokenInfo | null): SendReview {
  if (token === null) return { to, amount: parseUnits(amount, 18), decimals: 18, unit: 'ETH' }
  const decimals = info?.decimals
  if (decimals === undefined || !Number.isInteger(decimals) || decimals < 0 || decimals > 255) {
    throw new Error('Couldn’t read this token’s decimals. Check the token contract and choose Review to try again.')
  }
  return { to, token, amount: parseUnits(amount, decimals), decimals, unit: tokenUnit(info?.symbol) }
}

export function relayedLine(relay: RelayedView | null, wallet?: boolean): string {
  return relay?.status === 'included'
    ? relay.callSuccess === false
      ? `The relayer sent it, but ${wallet ? 'your wallet’s' : 'the Safe’s'} call failed: the nonce is used.`
      : 'The relayer sent it: executed.'
    : relay?.status === 'waiting'
      ? `Handed to the relayer: ${relay.reason ?? 'it sends it soon'}.`
      : 'Handed to the relayer: it sent it and waits for a block.'
}
