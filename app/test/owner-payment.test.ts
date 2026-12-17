// Payment refusals use the candidate member runtime from the checked-in creation bytecode.
import manifest from '../../contracts/flat-owner.json'

import { type Address, createPublicClient, custom, encodeFunctionData } from 'viem'
import { describe, expect, it } from 'vitest'
import { type Ctx, isOwnerContract } from '../src/lib/chain'
import { CHAINS } from '../src/lib/chains'
import { type Env, payees, refusePaymentToOwner } from '../src/lib/flows'
import { ERC20_ABI, batchTx, decode, safeTx } from '../src/lib/safe'
import { directCore } from './helpers'

const SAFE = '0x00000000000000000000000000000000000000b0' as Address
const OWN = '0x00000000000000000000000000000000000000a1' as Address
const OTHER_OWNER = '0x00000000000000000000000000000000000000a2' as Address
const PERSON = '0x00000000000000000000000000000000000000c3' as Address
const TOKEN = '0x00000000000000000000000000000000000000d4' as Address
const CLONE = '0x00000000000000000000000000000000000000e5' as Address
const EARLIER = '0x00000000000000000000000000000000000000f6' as Address
const BARE = '0x00000000000000000000000000000000000000a7' as Address

const core = directCore()
/** The ERC-1167 proxy to `to`, written out here rather than taken from the app. */
const proxy = (to: string) => `0x363d3d373d3d3d363d73${to}5af43d82803e903d91602b57fd5bf3`
/** A member's code: that proxy followed by its 32-byte genesis key. */
const member = (to: string) => proxy(to) + '42'.repeat(32)
const IMPLEMENTATION = manifest.contracts.FlatSafeOwner.address.slice(2)

const ctx: Ctx = {
  chain: CHAINS[0],
  rpcUrl: 'test',
  client: createPublicClient({
    transport: custom({
      async request({ method, params }) {
        if (method !== 'eth_getCode') throw new Error(`unexpected ${method}`)
        const a = (params as [string])[0].toLowerCase()
        if (a === OTHER_OWNER) return member(IMPLEMENTATION)
        if (a === BARE) return proxy(IMPLEMENTATION)
        if (a === CLONE) return member('11'.repeat(20))
        return a === EARLIER ? '0x3d602d80600a3d3981f3' : a === TOKEN ? '0x02' : '0x'
      },
    }),
  }) as unknown as Ctx['client'],
}
const env = { core } as unknown as Env

const eth = (to: Address, value = 10n ** 16n) => safeTx({ to, value, nonce: 4n })
const tokenTo = (to: Address) => safeTx({ to: TOKEN, data: encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [to, 5n] }), nonce: 4n })
const refused = (tx: ReturnType<typeof eth>) => refusePaymentToOwner(env, ctx, SAFE, tx, OWN)

describe('payments to a Winterlock signer contract', () => {
  it('ETH to the member’s own signer contract: refused (the first wired board’s nonce 4)', async () => {
    await expect(refused(eth(OWN))).rejects.toThrow(/your Winterlock signer contract\. It can’t receive ETH, so the transaction could never execute/)
  })

  it('an empty call to it, without ETH, reverts as well: refused', async () => {
    await expect(refused(eth(OWN, 0n))).rejects.toThrow(/can’t receive ETH/)
  })

  it('tokens to it: refused, they would stay there', async () => {
    await expect(refused(tokenTo(OWN))).rejects.toThrow(/tokens .* your Winterlock signer contract\. It can’t move them/)
  })

  it('ETH to another member’s signer contract (a co-signer of the Safe): refused', async () => {
    await expect(isOwnerContract(ctx, env.core, OTHER_OWNER)).resolves.toBe(true)
    await expect(refused(eth(OTHER_OWNER))).rejects.toThrow(/another member’s Winterlock signer contract/)
  })

  it('a call in a batch: refused', async () => {
    const b = batchTx([{ to: PERSON, value: 1n, data: '0x' }, { to: OWN, value: 1n, data: '0x' }], 4n)
    expect(payees(decode(b, SAFE).decoded).map((p) => p.to.toLowerCase())).toEqual([PERSON, OWN])
    await expect(refused(b)).rejects.toThrow(/your Winterlock signer contract/)
  })

  it('ETH and tokens to anyone else: allowed', async () => {
    await expect(refused(eth(PERSON))).resolves.toBeUndefined()
    await expect(refused(tokenTo(PERSON))).resolves.toBeUndefined()
    await expect(refused(eth(TOKEN))).resolves.toBeUndefined()
  })

  it('other contracts do not match the candidate runtime', async () => {
    await expect(isOwnerContract(ctx, env.core, CLONE)).resolves.toBe(false)
    await expect(isOwnerContract(ctx, env.core, EARLIER)).resolves.toBe(false)
    // The proxy without a genesis key is no member.
    await expect(isOwnerContract(ctx, env.core, BARE)).resolves.toBe(false)
    await expect(refused(eth(CLONE))).resolves.toBeUndefined()
  })

  it('a call with data and no ETH to the signer contract: allowed (the Safe may call its signer)', async () => {
    await expect(refused(safeTx({ to: OWN, data: '0x12345678', nonce: 4n }))).resolves.toBeUndefined()
  })
})
