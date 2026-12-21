// A queued transaction's review (screens/transaction.tsx) in words: its title says what it does,
// "Send 0.001 ETH to Ann Example", the recipient named from the member's own records (else its
// short address), and each signer named as "You", by its address's name, or by the name of the
// Winterlock Wallet it signs for in the address book (lib/solo.ts), never a raw address alone.

import { getAddress, parseEther, parseUnits } from 'viem'
import { describe, expect, it } from 'vitest'
import type { Decoded } from '../src/lib/safe'
import { soloSafe } from '../src/lib/solo'
import { signerName, txTitle } from '../src/screens/transaction'

const ANN = getAddress('0x00000000000000000000000000000000000a11ce')
const SIGNER = getAddress('0xe2A2554d6AfAA0c827BAcD818DfB9256F1F50eFF')
const USDC = '0x1c7d4b196cb0c7b01d743fbc6116a902379c7238'
const book = new Map<string, string>([[ANN, 'Ann Example'], [soloSafe(SIGNER), 'Bob Example']])
const name = (a: string) => book.get(getAddress(a)) ?? null

describe('the review’s title', () => {
  it('a transfer says what it sends and to whom, by name where one is known', () => {
    expect(txTitle({ kind: 'eth', to: ANN, value: parseEther('0.001') } as Decoded, {}, name)).toBe('Send 0.001 ETH to Ann Example')
    const usdc = { kind: 'erc20', to: SIGNER, token: getAddress(USDC), amount: parseUnits('12.5', 6) } as Decoded
    expect(txTitle(usdc, { [USDC]: { symbol: 'USDC', decimals: 6 } } as never, name)).toBe('Send 12.5 USDC to 0xe2A255…F50eFF')
  })

  it('anything else, or a token it doesn’t know, is a Transaction', () => {
    expect(txTitle({ kind: 'erc20', to: ANN, token: getAddress(USDC), amount: 1n } as Decoded, {}, name)).toBe('Transaction')
    expect(txTitle({ kind: 'cancel' } as Decoded, {}, name)).toBe('Transaction')
  })
})

describe('a signer on the review', () => {
  it('the member’s own is "You"; another by its address’s name, else its Winterlock Wallet’s; none where nothing names it', () => {
    expect(signerName({ shown: SIGNER, role: 'you' }, name)).toBe('You')
    expect(signerName({ shown: SIGNER, role: 'owner' }, name)).toBe('Bob Example')
    expect(signerName({ shown: ANN, role: 'owner' }, name)).toBe('Ann Example')
    expect(signerName({ shown: getAddress('0x0000000000000000000000000000000000000ca7'), role: 'owner' }, name)).toBeNull()
    expect(signerName({ shown: '', role: null }, name)).toBeNull()
  })
})
