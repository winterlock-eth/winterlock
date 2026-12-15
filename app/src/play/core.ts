// Read-only Safe hash fixture for the design catalog.
import { bytesToHex, getAddress, hashTypedData, hexToBytes } from 'viem'
import type { Core } from '../lib/keylog'

type Op = (args: any, progress: (done: number, total: number) => void) => unknown


const SAFE_TX = {
  SafeTx: [
    { name: 'to', type: 'address' },
    { name: 'value', type: 'uint256' },
    { name: 'data', type: 'bytes' },
    { name: 'operation', type: 'uint8' },
    { name: 'safeTxGas', type: 'uint256' },
    { name: 'baseGas', type: 'uint256' },
    { name: 'gasPrice', type: 'uint256' },
    { name: 'gasToken', type: 'address' },
    { name: 'refundReceiver', type: 'address' },
    { name: 'nonce', type: 'uint256' },
  ],
} as const

/** A SafeTx as lib/safe.ts's encodeForCore lays it out, hashed as Safe does (EIP-712). */
function safeTxHash(chain: number, safe: Uint8Array, tx: Uint8Array): Uint8Array {
  const big = (at: number) => BigInt(bytesToHex(tx.slice(at, at + 32)))
  const addr = (at: number) => getAddress(bytesToHex(tx.slice(at, at + 20)))
  const message = {
    to: addr(0),
    value: big(20),
    data: bytesToHex(tx.slice(221)),
    operation: tx[52],
    safeTxGas: big(53),
    baseGas: big(85),
    gasPrice: big(117),
    gasToken: addr(149),
    refundReceiver: addr(169),
    nonce: big(189),
  }
  return hexToBytes(hashTypedData({ domain: { chainId: chain, verifyingContract: getAddress(bytesToHex(safe)) }, types: SAFE_TX, primaryType: 'SafeTx', message }))
}

const device: Record<string, Op> = {
  forgetKeys: () => true,
  safeTxHash: (a: { chain: number; safe: Uint8Array; tx: Uint8Array }) => safeTxHash(a.chain, a.safe, a.tx),
}

function standInOps() {
  return new Proxy(device, {
    get: (o, op: string) =>
      o[op] ??
      (() => {
        throw new Error(`${op}: the play page’s stand-in core doesn’t do this (src/play/core.ts)`)
      }),
  })
}

/** The device operations, called directly (the sample data's chain uses them). */
export function standInCore(): Core {
  const ops = standInOps()
  return { call: async (op, args, progress) => ops[op](args, progress ?? (() => {})) as any }
}
