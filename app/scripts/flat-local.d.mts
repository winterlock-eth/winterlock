import type { ChildProcess } from 'node:child_process'
import type { Address, Hex, PublicActions, WalletClient } from 'viem'
import manifest from '../../contracts/flat-owner.json'

interface FlatLocal {
  url: string
  account: Address
  client: WalletClient & PublicActions
  factory: Address
  singleton: Address
  fallbackHandler: Address
  deployer: Address
  /** the listed test token TST, its supply with `account` */
  token: Address
  implementation: Address
  manifest: typeof manifest
}

export function setupFlatLocal(url: string): Promise<FlatLocal>
export function startFlatLocal(port?: number, chainId?: number): Promise<FlatLocal & { proc: ChildProcess }>
export function rowStampSlot(row: bigint): Hex
