// What Add a Safe's search says (screens/wallet-team.tsx, walletJoin): with none found, "None yet"
// only where every way answered; one that didn't could have found a Safe, so its reason is said.
import { beforeEach, expect, it, vi } from 'vitest'
import type { Env } from '../src/lib/flows'
import { walletJoin } from '../src/screens/wallet-team'

const says = vi.hoisted(() => ({ relayer: undefined as string | undefined, chain: undefined as string | undefined }))
vi.mock('../src/lib/find-safes', async (orig) => ({
  ...(await orig<typeof import('../src/lib/find-safes')>()),
  findByRelayer: async (_e: unknown, _o: unknown, _s: unknown, [chain]: unknown[]) => [{ chain, found: [], error: says.relayer }],
  findOnChain: async (_e: unknown, _o: unknown, _s: unknown, [chain]: unknown[]) => [{ chain, found: [], error: says.chain }],
  findByService: async () => [],
}))
vi.mock('../src/lib/services', async (orig) => ({ ...(await orig<typeof import('../src/lib/services')>()), serviceOn: async () => false }))

const wallet = { safe: `0x${'5a'.repeat(20)}`, owner: `0x${'0a'.repeat(20)}` } as unknown as Parameters<typeof walletJoin>[0]
const find = () => walletJoin(wallet, 11155111).find!({ db: {} } as unknown as Env, () => {})

beforeEach(() => Object.assign(says, { relayer: undefined, chain: undefined }))

it('every way answered with none: none', async () => {
  expect(await find()).toEqual([])
})

it('one way or both without an answer, and none found: why', async () => {
  says.relayer = 'The relayer didn’t answer.'
  await expect(find()).rejects.toThrow('The relayer didn’t answer.')
  says.chain = 'The node didn’t answer.'
  await expect(find()).rejects.toThrow('The relayer didn’t answer.')
})
