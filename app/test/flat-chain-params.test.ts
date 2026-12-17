import { getAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import testnets from '../../contracts/flat-testnets.json'
import { flatChainParams, historyFloor, recordedDeployBlock } from '../src/lib/flat-chain-params'

const TESTNETS = [11155111, 421614, 84532]
type Record = { status: string, contracts: { [name: string]: { address: string, block: number | string } } }
const record = (chain: number) => (testnets.chains as { [chain: string]: Record })[String(chain)]

describe('the test networks\' deployment blocks', () => {
  it('come from the deployment record, at its first deployed contract', () => {
    expect(recordedDeployBlock(84532)).toBe(72_227_521n)
    expect(recordedDeployBlock(421614)).toBe(337_989_243n)
    expect(recordedDeployBlock(11155111)).toBe(12_345_292n)
    for (const chain of TESTNETS) {
      expect(flatChainParams(chain).deployBlock).toBe(recordedDeployBlock(chain))
      expect(historyFloor(chain)).toBe(recordedDeployBlock(chain))
      expect(historyFloor(chain, recordedDeployBlock(chain) + 10n)).toBe(recordedDeployBlock(chain) + 10n)
    }
  })

  it('belong to the manifest\'s contracts at the manifest\'s addresses', () => {
    const contracts = manifest.contracts as { [name: string]: { address: string } }
    for (const chain of TESTNETS) {
      const deployed = record(chain)
      expect(deployed.status).toBe('deployed')
      expect(Object.keys(deployed.contracts).sort()).toEqual(Object.keys(contracts).sort())
      for (const [name, c] of Object.entries(deployed.contracts)) expect(getAddress(c.address)).toBe(getAddress(contracts[name].address))
      // Deployed, or recorded with no transaction until the signed-deadline implementation is
      // deployed on the test networks (the wallet then finds no code there and refuses).
      // Drop the second case after that deployment.
      const owner = deployed.contracts.FlatSafeOwner as unknown as { block: number | string, txHash: string, note?: string }
      if (typeof owner.block !== 'number') expect([owner.block, owner.txHash, owner.note?.startsWith('not deployed yet')]).toEqual(['', '', true])
    }
  })

  it('are refused for a chain without a record', () => {
    expect(() => recordedDeployBlock(1)).toThrow(/No recorded deployment/)
    expect(() => historyFloor(8453)).toThrow(/No deployment block/)
  })
})
