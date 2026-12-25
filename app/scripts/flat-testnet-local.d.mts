import type { ChildProcess } from 'node:child_process'
import type { Address, PublicActions, WalletClient } from 'viem'

interface TestnetCopy {
  url: string
  client: WalletClient & PublicActions
  account: Address
  /** the relayer's settings that name the copy's stand-ins */
  relayerEnv: Record<string, string>
  usdc: Address | undefined
  /** sets `account`'s balance of the stand-in USDC, in millionths */
  giveUsdc(account: Address, amount: bigint): Promise<unknown>
}

export function stageTestnet(url: string, chainId: number, deployGas?: bigint): Promise<TestnetCopy>
export function startTestnetCopy(chainId?: number): Promise<TestnetCopy & { proc: ChildProcess }>
export function startTestnetRelayer(copy: TestnetCopy, chainId: number, dir: string, settings?: Record<string, number | bigint>): Promise<{
  url: string
  setupAccount: Address
  senderAccount: Address
  feeAccount: Address
  stop(): Promise<void>
}>
