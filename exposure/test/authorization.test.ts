import { describe, expect, it } from 'vitest'
import { authorizationInventory, checkSafe, ownerThreshold } from '../src/lib'
import { FakeChain, SOME_CODE, addr } from './fake'

describe('owner positions and execution', () => {
  it('distinguishes base and hypothetical increased thresholds for the same three owners', () => {
    const grants = ['exposed', 'exposed', 'hash-based'] as const
    expect(ownerThreshold(grants, 2)).toMatchObject({ classicalAlone: 'yes', hashBasedAlone: 'no' })
    expect(ownerThreshold(grants, 3)).toMatchObject({ classicalAlone: 'no', hashBasedAlone: 'no' })
    expect(ownerThreshold(['exposed', 'hash-based', 'hash-based'], 2)).toMatchObject({ classicalAlone: 'no', hashBasedAlone: 'yes' })
  })

  it('preserves uncertainty where unknown owners could change the result', () => {
    expect(ownerThreshold(['not-known', 'unknown'], 2)).toMatchObject({ classicalAlone: 'unknown', hashBasedAlone: 'no', exposed: 0 })
    expect(ownerThreshold(['hash-based'], 0).classicalAlone).toBe('unknown')
    expect(ownerThreshold(['hash-based'], 2).hashBasedAlone).toBe('unknown')
  })

  it('shows the same raw slot separately from version support and policy evaluation', async () => {
    const c = new FakeChain(1)
    const guard = addr('guard')
    const safe = addr('team')
    const parent = addr('parent')
    const owners = [c.key(addr('key'), 1)]
    const options = { client: c.client(), chainId: 1, service: null }
    const read = async () => authorizationInventory(await checkSafe(safe, options))
    c.safe(safe, { owners, threshold: 1, guard, moduleGuard: guard })
    expect(await read()).toMatchObject({
      transactionGuard: { status: 'assigned' }, moduleGuard: { status: 'unsupported', address: guard },
    })
    c.safe(safe, { owners, threshold: 1, guard, moduleGuard: guard, singleton: '0xFf51A5898e281Db6DfC7855790607438dF2ca44b' })
    expect(await read()).toMatchObject({
      transactionGuard: { status: 'assigned' }, moduleGuard: { status: 'assigned' }, execution: 'unassessed',
    })
    c.safe(parent, { owners: [safe], threshold: 1 })
    expect(authorizationInventory(await checkSafe(parent, options)).ownerThreshold?.classicalAlone).toBe('unknown')
    c.safe(safe, { owners, threshold: 1, code: SOME_CODE })
    expect(await read()).toMatchObject({ ownerThreshold: null, moduleGuard: { status: 'unknown' } })
  })
})
