// A second local network beside connectFlat's.
import { createPublicClient, http, walletActions } from 'viem'
import { onTestFinished } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import type { Local } from '../src/lib/flat-owner'

/** Another network, as the test networks are to each other: a local wallet itself knows only one. */
export async function another(): Promise<Local> {
  const { proc, url } = await startFlatLocal(0, 31338)
  onTestFinished(() => { proc.kill() })
  const client = createPublicClient({ transport: http(url), pollingInterval: 100, cacheTime: 0 }).extend(walletActions)
  const [account] = await client.getAddresses()
  const send: Local['send'] = async (to, data, value = 0n) => {
    const receipt = await client.waitForTransactionReceipt({ hash: await client.sendTransaction({ chain: null, account, to, data, value }) })
    if (receipt.status !== 'success') throw new Error('Local transaction reverted.')
    return receipt
  }
  return { chain: 31338, client: client as unknown as Local['client'], account, send, relayer: undefined, testnet: false }
}
