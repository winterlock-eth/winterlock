// The tokens the flat wallet lists, per chain. A token payment goes only to a listed token, and
// only as transfer(address,uint256) (flat-intent.ts). Nothing here comes from a site or an RPC.
import { type Address, type Hex, getAddress, getContractAddress } from 'viem'
import type { Local } from './flat-owner'
import { FLAT_DEPLOYER } from './flat-address'
import { ERC20_ABI } from './safe'
import local from './flat-test-token.json'

export interface FlatToken {
  address: Address
  symbol: string
  decimals: number
}

/** The local Anvil chains' test token, 6 decimals. scripts/flat-local.mjs deploys it through the
 * flat CREATE2 deployer, so its address follows from its code; the account that sends the
 * deployment gets the supply. flat-test-token.json holds the build of this source with solc
 * 0.8.28, optimizer on, 200 runs, EVM version cancun, no metadata hash:
 *
 *   // SPDX-License-Identifier: MIT
 *   pragma solidity 0.8.28;
 *
 *   contract TestToken {
 *       string public constant name = "Test token";
 *       string public constant symbol = "TST";
 *       uint8 public constant decimals = 6;
 *       mapping(address => uint256) public balanceOf;
 *       mapping(address => mapping(address => uint256)) public allowance;
 *       event Transfer(address indexed from, address indexed to, uint256 value);
 *       event Approval(address indexed owner, address indexed spender, uint256 value);
 *
 *       constructor() {
 *           balanceOf[tx.origin] = 1e15;
 *       }
 *
 *       function transfer(address to, uint256 value) external returns (bool) {
 *           balanceOf[msg.sender] -= value;
 *           balanceOf[to] += value;
 *           emit Transfer(msg.sender, to, value);
 *           return true;
 *       }
 *
 *       function approve(address spender, uint256 value) external returns (bool) {
 *           allowance[msg.sender][spender] = value;
 *           emit Approval(msg.sender, spender, value);
 *           return true;
 *       }
 *
 *       function transferFrom(address from, address to, uint256 value) external returns (bool) {
 *           allowance[from][msg.sender] -= value;
 *           balanceOf[from] -= value;
 *           balanceOf[to] += value;
 *           emit Transfer(from, to, value);
 *           return true;
 *       }
 *   }
 */
export const LOCAL_TEST_TOKEN: FlatToken = Object.freeze({
  address: getContractAddress({ opcode: 'CREATE2', from: FLAT_DEPLOYER, salt: local.salt as Hex, bytecode: local.initCode as Hex }),
  symbol: local.symbol,
  decimals: local.decimals,
})

function checked(token: FlatToken): FlatToken {
  if (!/^[A-Za-z0-9.]{1,11}$/.test(token.symbol) || token.symbol.toUpperCase() === 'ETH' ||
      !Number.isInteger(token.decimals) || token.decimals < 0 || token.decimals > 36)
    throw new Error('Invalid listed token.')
  return Object.freeze({ address: getAddress(token.address), symbol: token.symbol, decimals: token.decimals })
}

/** Circle's native USDC on the release networks, Ethereum, Arbitrum One and Base, as Circle lists
 * it (https://developers.circle.com/stablecoins/usdc-contract-addresses, read 15 Dec 2026): the
 * same addresses lib/prices.ts prices (PRICED). Circle's FiatToken returns true from transfer. These
 * lists name tokens only: the flat wallet runs on local chains and, in a development build, on the
 * test networks (flat-networks.ts). There Circle's test USDC (symbol USDC, 6 decimals: read on each
 * network 15 Dec 2026) is what a relayer's first balance gives a new Safe. */
const USDC: Record<number, Address> = {
  1: '0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48',
  42161: '0xaf88d065e77c8cC2239327C5EDb3A432268e5831',
  8453: '0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913',
  11155111: '0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238',
  421614: '0x75faf114eafb1BDbe2F0316DF893fd58CE46AA4d',
  84532: '0x036CbD53842c5426634e7929541eC2318f3dCF7e',
}

// A listed token's transfer must return true (flat-intent.ts): tokens that return nothing
// (USDT-style) need a different rule before they can be listed.
// The test token is listed on local chain 31337 in development builds only.
const lists = new Map<number, readonly FlatToken[]>([
  ...Object.entries(USDC).map(([chain, address]) => [Number(chain), Object.freeze([checked({ address, symbol: 'USDC', decimals: 6 })])] as const),
  ...(import.meta.env.DEV ? [[31337, [LOCAL_TEST_TOKEN]] as const] : []),
])

export function flatTokens(chain: number): readonly FlatToken[] {
  return lists.get(chain) ?? []
}

/** A chain's list as plain records, for screens that show held tokens. */
export function listedTokens(chain: number): FlatToken[] {
  return flatTokens(chain).map(t => ({ ...t }))
}

/** The listed token at this address, exactly as listed. */
export function listedToken(chain: number, address: Address): FlatToken | undefined {
  return flatTokens(chain).find(t => t.address === getAddress(address))
}

/** Replace a chain's list, for tests. */
export function setFlatTokens(chain: number, tokens: FlatToken[]) {
  const list = tokens.map(checked)
  if (new Set(list.map(t => t.address)).size !== list.length) throw new Error('A token is listed twice.')
  lists.set(chain, Object.freeze(list))
}

/** The Safe's balance of each listed token that has code on this chain. */
export async function flatTokenBalances(local: Local, safe: Address): Promise<{ token: FlatToken; balance: bigint }[]> {
  const out = await Promise.all(flatTokens(local.chain).map(async token => {
    const code = await local.client.getCode({ address: token.address })
    if (!code || code === '0x') return
    const balance = await local.client.readContract({ address: token.address, abi: ERC20_ABI, functionName: 'balanceOf', args: [safe] })
    return { token, balance }
  }))
  return out.filter(b => b !== undefined)
}
