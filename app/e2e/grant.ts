// Give the local relayer a Sepolia USDC balance on Anvil for the free setup journey.
import { encodeAbiParameters, getAddress, keccak256, pad, parseAbi, toHex } from 'viem'
import type { LocalChain } from './local'
import { RELAYER_SENDER, type TestRelayer } from './relayer'

export const USDC = getAddress('0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238')
const ERC20 = parseAbi(['function balanceOf(address) view returns (uint256)'])
export const usdcBalance = (chain: LocalChain, a: `0x${string}`) => chain.client().readContract({ address: USDC, abi: ERC20, functionName: 'balanceOf', args: [a] })

export async function startGrantRelayer(chain: LocalChain, relayer: TestRelayer) {
  await relayer.start(chain, { RELAYER_FREE_SETUPS_11155111: '1', RELAYER_GRANT_USDC_11155111: '10', RELAYER_GRANTS_PER_DAY_11155111: '20' })
  // the relayer's sending account (anvil's public key) as a plain account holding 20 USDC: on
  // Sepolia it holds an EIP-7702 delegation, and USDC would check its signature as a contract's
  const sender = RELAYER_SENDER
  await chain.client().request({ method: 'anvil_setCode' as any, params: [sender, '0x'] as any })
  const want = 20_000_000n
  for (let slot = 0n; slot < 20n; slot++) {
    const key = keccak256(encodeAbiParameters([{ type: 'address' }, { type: 'uint256' }], [sender, slot]))
    const before = await chain.client().getStorageAt({ address: USDC, slot: key })
    await chain.client().request({ method: 'anvil_setStorageAt' as any, params: [USDC, key, pad(toHex(want), { size: 32 })] as any })
    if ((await usdcBalance(chain, sender)) === want) break
    await chain.client().request({ method: 'anvil_setStorageAt' as any, params: [USDC, key, before ?? pad('0x0', { size: 32 })] as any })
    if (slot === 19n) throw new Error('USDC’s balance slot was not found')
  }
}
