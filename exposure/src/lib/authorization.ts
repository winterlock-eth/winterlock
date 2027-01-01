import { assessActions } from './actions'
import { approvalTrace, contractSelector } from './approval'
import type { Address } from 'viem'
import type { OwnerClass, SafeReport } from './types'

type Reach = 'yes' | 'no' | 'unknown'

/** Counts owner positions only. Does not assume independent people, usable keys,
 * working contract signatures, or permission to perform any particular action. */
export function ownerThreshold(classes: readonly OwnerClass[], threshold: number) {
  const count = (kind: OwnerClass) => classes.filter(c => c === kind).length
  const exposed = count('exposed')
  const classical = exposed + count('not-known')
  const hashBased = count('hash-based')
  const unknown = count('unknown')
  const reach = (known: number): Reach => {
    if (!Number.isSafeInteger(threshold) || threshold < 1 || threshold > classes.length) return 'unknown'
    if (known >= threshold) return 'yes'
    return known + unknown < threshold ? 'no' : 'unknown'
  }
  return {
    threshold, positions: classes.length, exposed, classical, hashBased, unknown,
    classicalAlone: reach(classical),
    hashBasedAlone: reach(hashBased),
  }
}


/** A slot assignment is evidence of configuration only. Support is conditional
 * on the detected version. Guard code and live policy are separate checks. */
export function authorizationInventory(r: SafeReport) {
  const version = r.official.proxy && r.official.singleton ? r.version : null
  const recognized = contractSelector(version) !== null
  function slot(address: Address | null, supported: boolean) {
    const status = !recognized ? 'unknown' : !supported ? 'unsupported' : address ? 'assigned' : 'empty'
    return { address, status } as const
  }
  const owners = r.owners.map(o => ({
    address: o.address,
    kind: o.facts.kind === 'contract' && o.facts.flat?.matched ? 'winterlock-flat' : o.facts.kind,
    class: o.class,
  }))
  const approvals = approvalTrace(r)
  return {
    version,
    runtimes: r.runtimes,
    approvals,
    approvalState: r.approvalState ?? null,
    actions: assessActions(r, approvals),
    owners,
    ownerThreshold: recognized ? ownerThreshold(owners.map(o => o.class), r.threshold) : null,
    transactionGuard: slot(r.guard, recognized),
    moduleGuard: slot(r.moduleGuard, version === '1.5.0'),
    modules: { addresses: r.modules, complete: r.modulesComplete },
    fallbackHandler: r.fallbackHandler,
    execution: 'unassessed' as const,
  }
}
