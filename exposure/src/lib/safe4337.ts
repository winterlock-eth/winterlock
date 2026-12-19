import type { Address, Hex } from 'viem'
import type { Deployment } from './deployments'

// Address registry and full deployed hashes are separate evidence. See ACTIONS.md.
export const MODULE_REVISION = '7138fe430b5c9fc43b0b7dce28a5888c97347578'
type Binding = Deployment & { entryPoint: Address; entryHash: Hex }
export const SAFE_4337: readonly Binding[] = [
  {
    role: 'handler', name: 'Safe4337Module', version: '0.2.0', chains: [1, 100],
    asset: 'src/assets/safe-4337-module/v0.2.0/safe-4337-module.json', variant: 'canonical',
    address: '0xa581c4A4DB7175302464fF3C06380BC3270b4037',
    hash: '0x1cc7d3ede9aaaaa4196c947e4852efb6d984ecfb3a9254d08855c61746a40c44',
    entryPoint: '0x5FF137D4b0FDCD49DcA30c7CF57E578a026d2789',
    entryHash: '0xc93c806e738300b5357ecdc2e971d6438d34d8e4e17b99b758b1f9cac91c8e70',
  },
  {
    role: 'handler', name: 'Safe4337Module', version: '0.3.0', chains: [1, 100],
    asset: 'src/assets/safe-4337-module/v0.3.0/safe-4337-module.json', variant: 'canonical',
    address: '0x75cf11467937ce3F2f357CE24ffc3DBF8fD5c226',
    hash: '0x2aea997c4e3cf0e2f333025372e219abcfde81c21fc2f8fb066414a5685dd3e0',
    entryPoint: '0x0000000071727De22E5E9d8BAf0edAc6f37da032',
    entryHash: '0x8db5ff695839d655407cc8490bb7a5d82337a86a6b39c3f0258aa6c3b582fc58',
  },
]
