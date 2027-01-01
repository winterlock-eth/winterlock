import { encodeAbiParameters, keccak256, zeroAddress, type Address } from 'viem'
import type { OwnerReport, SafeReport } from './types'

const DATA = '0x20c13b0b'
const HASH = '0x1626ba7e'
export const contractSelector = (version: string | null) =>
  version === '1.3.0' || version === '1.4.1' ? DATA : version === '1.5.0' ? HASH : null

export function callbackOnly(handler: SafeReport['runtimes']['fallbackHandler']) {
  return handler?.status === 'matched' && handler.name === 'DefaultCallbackHandler' && handler.version === '1.1.1'
}

/** Whether only a nested Safe's owners can answer its parent's signature requests: it has no message
 * handler, or a known one that can't answer or that asks those owners. Any other handler could accept
 * a signature by rules of its own. */
export function ownersAnswer({ runtimes }: SafeReport) {
  const h = runtimes.fallbackHandler
  return !h || (h.status === 'matched' && ['CompatibilityFallbackHandler', 'DefaultCallbackHandler', 'TokenCallbackHandler'].includes(h.name ?? ''))
}

// What the child's Safe passes on to *its* contract owners. Even when the
// forwarded bytes differ, the child's ECDSA owners sign the Safe message hash.
type ContractPayload = 'original-bytes' | 'safe-message-data' | 'safe-message-hash'

/** Only the fresh, nonempty contract-signature route. The child handler
 * translates the parent's request into a Safe message for the child's owners. */
export function nestedValidation(parent: string | null, child: SafeReport) {
  const selector = contractSelector(parent)
  const handler = child.runtimes.fallbackHandler
  const result = (status: 'unknown' | 'incompatible' | 'supported', reason: string, contractPayload?: ContractPayload) => ({
    selector, contractPayload, status, reason, childVersion: child.version, threshold: child.threshold,
    handler: handler?.address ?? null, handlerVersion: handler?.version ?? null,
  })
  if (!selector) return result('unknown', 'unsupported-parent')
  if (!contractSelector(child.version) || !child.official.proxy || !child.official.singleton) return result('unknown', 'unsupported-child')
  if (!handler) return result('incompatible', 'missing-handler')
  if (handler.status !== 'matched') return result('unknown', 'unverified-handler')
  if (callbackOnly(handler)) return result('incompatible', 'callback-only')
  if (handler.name !== 'CompatibilityFallbackHandler') return result('unknown', 'unsupported-handler')
  if (handler.version === '1.5.0' && selector === DATA) return result('incompatible', 'handler-requires-bytes32')
  if (handler.version !== child.version) return result('unknown', 'unsupported-handler-pair')
  if (child.threshold < 1) return result('unknown', 'unset-threshold')
  return result('supported', 'safe-message', handler.version === '1.3.0' ? 'original-bytes'
    : handler.version === '1.4.1' ? 'safe-message-data' : 'safe-message-hash')
}

export type Validation = ReturnType<typeof nestedValidation>
type Dependency = { kind: 'credential' | 'verifier' | 'delegate' | 'manager'; id: string }
type Route = {
  path: Address[]
  purpose: 'transaction' | 'message'
  kind: OwnerReport['facts']['kind'] | 'winterlock-flat'
  selector: typeof DATA | typeof HASH | null
  status: 'supported' | 'conditional' | 'unknown' | 'incompatible'
  reason: string
  dependencies: Dependency[]
  nested?: Validation
  flat?: Extract<OwnerReport['facts'], { kind: 'contract' }>['flat']
}

/** Trace positions, never people. A repeated key may satisfy distinct requests
 * with distinct signatures. Shared infrastructure alone supplies no votes. */
export function approvalTrace(root: SafeReport) {
  const routes: Route[] = []
  const uses = new Map<string, Dependency & { paths: Address[][] }>()
  let complete = true

  function visit(safe: SafeReport, path: Address[]): Set<string> {
    const selector = contractSelector(safe.version)
    const counts = new Map<string, number>()
    for (const owner of safe.owners) {
      // Bound repeated expansion of a shared subtree, even for caller-supplied reports.
      if (routes.length >= 2048) { complete = false; break }
      const f = owner.facts
      const route: Route = {
        path: [...path, owner.address], purpose: path.length ? 'message' : 'transaction',
        kind: f.kind, selector, status: 'unknown', reason: 'unknown-contract', dependencies: [],
      }
      routes.push(route)
      const keys = new Set<string>()
      function depend(kind: Dependency['kind'], id: string) {
        const dependency = { kind, id }
        if (route.dependencies.some(d => d.kind === kind && d.id === id)) return
        route.dependencies.push(dependency)
        const name = kind + '/' + id
        const item = uses.get(name) ?? { ...dependency, paths: [] }
        item.paths.push(route.path)
        uses.set(name, item)
      }
      function credential(id: string) {
        depend('credential', id)
        keys.add(id)
      }
      if (!selector || !safe.official.proxy || !safe.official.singleton) {
        route.reason = 'unsupported-parent'
        continue
      }
      switch (f.kind) {
        case 'key':
        case 'delegated-key': {
          route.selector = null
          const delegated = f.kind === 'delegated-key'
          if (delegated) depend('delegate', f.delegate)
          route.reason = delegated ? 'ecdsa-with-unassessed-delegate' : 'ecdsa'
          // A blank, unused address might be a counterfactual contract.
          if (!delegated && owner.class !== 'exposed') {
            route.status = 'conditional'
            route.reason = 'unconfirmed-key'
            break
          }
          route.status = 'supported'
          credential('secp256k1/' + owner.address.toLowerCase())
          break
        }
        case 'passkey':
        case 'passkey-shared': {
          if (f.kind === 'passkey-shared' && !f.configured) {
            route.reason = 'unconfigured-passkey'
            break
          }
          const point = encodeAbiParameters([{ type: 'uint256' }, { type: 'uint256' }], [f.x, f.y])
          depend('credential', 'p256/' + keccak256(point))
          route.status = 'conditional'
          route.reason = 'passkey-verifier-unassessed'
          break
        }
        case 'standard':
          depend('verifier', f.verifier)
          if (!f.verifierKind) route.reason = 'unsupported-verifier'
          else if (f.frameModule !== zeroAddress) route.reason = 'unassessed-frame-module'
          else {
            credential(f.verifierKind.scheme + '/' + keccak256(f.key))
            route.status = 'supported'
            route.reason = 'standard-owner'
          }
          break
        case 'safe': {
          const validation = nestedValidation(safe.version, f.report)
          route.nested = validation
          route.status = validation.status
          route.reason = validation.reason
          if (validation.status === 'supported') {
            for (const id of visit(f.report, route.path)) keys.add(id)
          }
          break
        }
        case 'contract': {
          if (!f.flat) break
          route.kind = 'winterlock-flat'
          route.flat = f.flat
          route.reason = f.flat.matched ? 'flat-rows-incomplete' : 'unverified-flat-implementation'
          if (f.flat.limited) route.reason = 'flat-member-cap'
          for (const row of f.flat.rows) {
            if (row.status !== 'active') continue
            const scheme = row.scheme === 'leanSphincsF' ? 'leanSphincs-f' : row.scheme === 'leanSphincsOriginal' ? 'leanSphincs' : 'd6'
            const id = scheme + '/' + row.credentialHash
            depend('verifier', row.verifier)
            if (row.rights & 1) depend('manager', id)
            if (!row.inScope || !(row.rights & (path.length ? 16 : 8))) continue
            if (row.height) {
              if (path.length || safe.nonce === null) continue
              const offset = safe.nonce - BigInt(row.start)
              if (offset < 0n || offset >= 1n << BigInt(row.height - 1)) continue
            }
            // A live grant can be reported, but incomplete history and one-time
            // key state prevent inferring a usable approval from it.
            depend('credential', id)
            route.status = 'conditional'
          }
          break
        }
        case 'cycle':
        case 'unread':
          route.reason = f.kind
          break
        case 'not-read':
          route.reason = f.why
          break
      }
      for (const id of keys) counts.set(id, (counts.get(id) ?? 0) + 1)
    }
    const met = new Set<string>()
    for (const [id, count] of counts) if (safe.threshold > 0 && count >= safe.threshold) met.add(id)
    return met
  }

  const singleCredentialQuorums = [...visit(root, [])]
  return {
    routes, shared: [...uses.values()].filter(item => item.paths.length > 1),
    singleCredentialQuorums, truncated: !complete, independence: 'unproven' as const,
  }
}
