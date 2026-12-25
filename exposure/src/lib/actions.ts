import { actionLabel, actionName } from './action-text'
import type { Address } from 'viem'
import { approvalTrace, contractSelector } from './approval'
import { messageHandler, type ApprovalState } from './approval-state'
import type { SafeReport } from './types'

export type Action = 'payment' | 'configuration' | 'message' | 'user-operation'
type Method = 'fresh' | 'hash-and-sender' | 'signed-message' | 'module' | 'safe4337'
type State = 'modeled' | 'unknown' | 'unavailable'
type Requirement = 'classical-possible' | 'pq-required' | 'already-approved' | 'sender-dependent' | 'unknown' | 'not-applicable'
type Reach = 'yes' | 'no' | 'unknown'
type Reason =
  | 'unsupported-safe' | 'unset-threshold' | 'fresh-threshold' | 'unknown-signers' | 'incompatible-signers'
  | 'transaction-guard' | 'module-guard' | 'modules-incomplete' | 'module-permissions' | 'no-modules'
  | 'missing-handler' | 'callback-only' | 'unknown-handler' | 'digest-needed' | 'approval-unread' | 'no-existing-votes'
  | 'existing-votes' | 'sender-unspecified' | 'sender-vote' | 'message-recorded' | 'message-not-recorded'
  | 'handler-no-userops' | 'module-not-enabled' | 'entrypoint-unverified' | 'userop-validation'

interface Result {
  state: State
  approval: Requirement
  withoutClassical: Reach
}
export interface ActionRoute extends Result {
  method: Method
  reason: Reason
  guard?: Address
}
export interface ActionResult extends Result {
  action: Action
  routes: ActionRoute[]
}

function unresolved(method: Method, reason: Reason, guard?: Address): ActionRoute {
  return { method, state: 'unknown', approval: 'unknown', withoutClassical: 'unknown', reason, guard }
}
function unavailable(method: Method, reason: Reason): ActionRoute {
  return { method, state: 'unavailable', approval: 'not-applicable', withoutClassical: 'no', reason }
}

type Trace = ReturnType<typeof approvalTrace>
type Position = { available: Reach; classical: Reach; hash: Reach }
const unknown: Position = { available: 'unknown', classical: 'unknown', hash: 'unknown' }
const blocked: Position = { available: 'no', classical: 'no', hash: 'no' }

function count(positions: Position[], threshold: number, field: keyof Position): Reach {
  if (positions.filter(p => p[field] === 'yes').length >= threshold) return 'yes'
  return positions.filter(p => p[field] !== 'no').length < threshold ? 'no' : 'unknown'
}

// Only new signatures. Each child has its own threshold. Count seats even when
// the same key can satisfy two of them, as recorded separately in approvalTrace.
function freshPositions(root: SafeReport, trace: Trace): Position[] {
  const routes = new Map(trace.routes.map(route => [route.path.join('/'), route]))
  function walk(safe: SafeReport, path: Address[]): Position[] {
    return safe.owners.map(owner => {
      const current = [...path, owner.address]
      const route = routes.get(current.join('/'))
      if (route?.status === 'incompatible') return blocked
      if (route?.status !== 'supported') return unknown
      if (owner.facts.kind === 'safe') {
        const child = owner.facts.report
        const positions = walk(child, current)
        return {
          available: count(positions, child.threshold, 'available'),
          classical: count(positions, child.threshold, 'classical'),
          hash: count(positions, child.threshold, 'hash'),
        }
      }
      return owner.class === 'hash-based'
        ? { available: 'yes', classical: 'no', hash: 'yes' }
        : { available: 'yes', classical: 'yes', hash: 'no' }
    })
  }
  return walk(root, [])
}

function fresh(positions: Position[], threshold: number): ActionRoute {
  if (threshold < 1) return unavailable('fresh', 'unset-threshold')
  const available = count(positions, threshold, 'available')
  if (available === 'no') return unavailable('fresh', 'incompatible-signers')
  if (available === 'unknown') return unresolved('fresh', 'unknown-signers')
  const classical = count(positions, threshold, 'classical')
  return {
    method: 'fresh', state: 'modeled', reason: 'fresh-threshold',
    approval: classical === 'yes' ? 'classical-possible' : classical === 'no' ? 'pq-required' : 'unknown',
    withoutClassical: count(positions, threshold, 'hash'),
  }
}

type Votes = NonNullable<ApprovalState['transaction'] | ApprovalState['message']>
function existing(safe: SafeReport, positions: Position[], votes?: Votes | null): ActionRoute {
  const method = 'hash-and-sender'
  if (safe.threshold < 1) return unavailable(method, 'unset-threshold')
  if (!votes) return unresolved(method, 'digest-needed')
  if (votes.approved.length >= safe.threshold) {
    return { method, state: 'modeled', approval: 'already-approved', withoutClassical: 'yes', reason: 'existing-votes' }
  }
  if ('action' in votes && !votes.sender) return unresolved(method, 'sender-unspecified')
  if (!votes.credited.length) return votes.unread.length ? unresolved(method, 'approval-unread') : unavailable(method, 'no-existing-votes')
  const remaining = positions.filter((_, i) => !votes.credited.includes(safe.owners[i].address))
  if (!votes.remaining) {
    return { method, state: 'modeled', approval: 'sender-dependent', withoutClassical: 'unknown', reason: 'sender-vote' }
  }
  const rest = fresh(remaining, votes.remaining)
  if (rest.state !== 'modeled') {
    if (votes.unread.length) return unresolved(method, 'approval-unread')
    return { ...rest, method }
  }
  if (votes.unread.length) return unresolved(method, 'approval-unread')
  // An owner acting as caller substitutes one position. If the remaining
  // positions still require PQ, the caller cannot remove that requirement.
  if (votes.senderOwner && !votes.approved.includes(votes.senderOwner)) {
    const approval = rest.approval === 'classical-possible' ? 'sender-dependent' : rest.approval
    return { method, state: 'modeled', approval, withoutClassical: 'unknown', reason: 'sender-vote' }
  }
  return { ...rest, method, reason: 'existing-votes' }
}

function guarded(route: ActionRoute, guard: Address | null, kind: 'transaction-guard' | 'module-guard'): ActionRoute {
  return guard && route.state !== 'unavailable' ? unresolved(route.method, kind, guard) : route
}

function summarize(action: Action, routes: ActionRoute[], nested: boolean): ActionResult {
  const result = (state: State, approval: Requirement, withoutClassical: Reach): ActionResult =>
    ({ action, routes, state, approval, withoutClassical })
  if (routes.every(r => r.state === 'unavailable')) return result('unavailable', 'not-applicable', 'no')
  const modeled = routes.filter(r => r.state === 'modeled')
  if (!modeled.length) return result('unknown', 'unknown', 'unknown')
  const positive = modeled.find(r => r.approval === 'already-approved') ?? modeled.find(r => r.approval === 'classical-possible')
  // Nested stored messages and hash approvals would require the exact child payloads.
  const gap = nested || routes.some(r => r.state === 'unknown' || r.approval === 'unknown')
  const approval = positive?.approval ?? (gap ? 'unknown' :
    modeled.some(r => r.approval === 'sender-dependent') ? 'sender-dependent' : 'pq-required')
  const continuity = modeled.some(r => r.withoutClassical === 'yes') ? 'yes'
    : gap || modeled.some(r => r.withoutClassical === 'unknown') ? 'unknown' : 'no'
  return result('modeled', approval, continuity)
}

export function assessActions(safe: SafeReport, trace = approvalTrace(safe)): ActionResult[] {
  const actions: Action[] = ['payment', 'configuration', 'message', 'user-operation']
  if (!safe.official.proxy || !safe.official.singleton || !contractSelector(safe.version)) {
    return actions.map(action => summarize(action, [unresolved(action === 'user-operation' ? 'safe4337' : 'fresh', 'unsupported-safe')], false))
  }
  const positions = freshPositions(safe, trace)
  const nested = safe.owners.some(o => o.facts.kind === 'safe')
  const moduleGuard = safe.version === '1.5.0' ? safe.moduleGuard : null
  const handler = messageHandler(safe)
  const tx = safe.approvalState?.transaction
  const message = safe.approvalState?.message
  const base = fresh(positions, safe.threshold)

  // A module makes the Safe act without its owners' signatures: it can send a payment, change the
  // settings, or have the Safe record a message, which its handler then accepts with an empty
  // signature. What a module may do isn't read here, and neither is a module guard: an enabled
  // module leaves the route unresolved for every one of these.
  const viaModule = !safe.modulesComplete ? unresolved('module', 'modules-incomplete', moduleGuard ?? undefined)
    : safe.modules.length ? unresolved('module', 'module-permissions', moduleGuard ?? undefined)
      : unavailable('module', 'no-modules')

  function transaction(action: 'payment' | 'configuration') {
    return summarize(action, [
      guarded(base, safe.guard, 'transaction-guard'),
      guarded(existing(safe, positions, tx?.action === action ? tx : null), safe.guard, 'transaction-guard'),
      viaModule,
    ], nested)
  }

  function messages() {
    if (handler === 'absent') return summarize('message', [unavailable('fresh', 'missing-handler')], false)
    if (handler === 'callback-only') return summarize('message', [unavailable('fresh', 'callback-only')], false)
    if (handler === 'unknown') return summarize('message', [unresolved('fresh', 'unknown-handler')], false)
    const saved: ActionRoute = !message ? unresolved('signed-message', 'digest-needed')
      : message.signed === null ? unresolved('signed-message', 'approval-unread')
        : message.signed ? { method: 'signed-message', state: 'modeled', reason: 'message-recorded', approval: 'already-approved', withoutClassical: 'yes' }
          : unavailable('signed-message', 'message-not-recorded')
    return summarize('message', [base, existing(safe, positions, message), saved, viaModule], nested)
  }

  function userOperation(): ActionRoute {
    const method = 'safe4337'
    const h = safe.runtimes.fallbackHandler
    if (!h) return unavailable(method, 'missing-handler')
    if (handler === 'compatibility' || handler === 'callback-only') return unavailable(method, 'handler-no-userops')
    if (handler !== 'module-compatibility') return unresolved(method, 'unknown-handler')
    if (!safe.modules.some(m => m.toLowerCase() === h.address.toLowerCase())) return safe.modulesComplete
      ? unavailable(method, 'module-not-enabled') : unresolved(method, 'modules-incomplete')
    const ep = safe.runtimes.entryPoint
    if (!ep || ep.observed !== ep.expectedHash) return unresolved(method, 'entrypoint-unverified')
    // The operation has its own hash and validation envelope. An ordinary
    // transaction approval cannot be carried across to it.
    if (safe.threshold < 1) return unavailable(method, 'unset-threshold')
    if (base.state !== 'modeled') return unresolved(method, 'userop-validation')
    return guarded({
      ...base, method, reason: 'userop-validation',
      approval: base.approval === 'classical-possible' ? base.approval : 'unknown',
      withoutClassical: base.withoutClassical === 'yes' ? 'yes' : 'unknown',
    }, moduleGuard, 'module-guard')
  }
  return [transaction('payment'), transaction('configuration'), messages(), summarize('user-operation', [userOperation()], nested)]
}

/** Keep these fields together at narrow UI boundaries. */
export function walletActions(safe: SafeReport) {
  const nested = safe.owners.some(o => o.facts.kind === 'safe')
  return assessActions(safe).map(({ action, state, approval, withoutClassical, routes }) => ({
    action, state, approval, withoutClassical,
    name: actionName[action], label: actionLabel({ state, approval }),
    unresolved: [...new Set([
      ...routes.filter(r => r.state === 'unknown' || r.approval === 'unknown').map(r => r.reason),
      ...nested && state !== 'unavailable' ? ['nested-approvals' as const] : [],
    ])],
  }))
}
