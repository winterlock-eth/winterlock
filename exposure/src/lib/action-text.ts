import type { ActionResult, ActionRoute } from './actions'

export const actionName = {
  payment: 'Payment',
  configuration: 'Change Safe settings',
  message: 'ERC-1271 message',
  'user-operation': 'ERC-4337 operation',
} satisfies Record<ActionResult['action'], string>

export function actionLabel(r: Pick<ActionResult, 'approval' | 'state'>) {
  if (r.state === 'unavailable') return 'Unavailable'
  return {
    'already-approved': 'Already approved',
    'classical-possible': 'Classical keys can suffice',
    'pq-required': 'PQ approval required',
    'sender-dependent': 'Depends on sender',
    unknown: 'Unknown',
    'not-applicable': 'Unavailable',
  }[r.approval]
}

export const methodName = {
  fresh: 'Fresh signatures',
  'hash-and-sender': 'Owner approvals',
  'signed-message': 'Stored message',
  module: 'Module execution',
  safe4337: 'Safe4337Module',
} satisfies Record<ActionRoute['method'], string>

export const actionReason = {
  'unsupported-safe': 'The Safe implementation could not be verified.',
  'unset-threshold': 'There is no signing threshold.',
  'fresh-threshold': 'The current owners can meet the threshold.',
  'unknown-signers': 'Some signing methods could not be verified.',
  'incompatible-signers': 'Too few compatible signing methods are available.',
  'transaction-guard': 'The transaction guard may restrict this action.',
  'module-guard': 'The module guard may restrict this action.',
  'modules-incomplete': 'The module list is incomplete.',
  'module-permissions': 'Enabled modules may have independent permissions.',
  'no-modules': 'No module is enabled.',
  'missing-handler': 'There is no fallback handler.',
  'callback-only': 'This handler only supports token callbacks.',
  'unknown-handler': 'This handler’s behavior has not been verified.',
  'digest-needed': 'No digest supplied. Stored approvals are unknown.',
  'approval-unread': 'Some approval records could not be read.',
  'no-existing-votes': 'No stored or sender votes apply.',
  'existing-votes': 'Stored owner votes count toward this threshold.',
  'sender-unspecified': 'The transaction sender is unspecified.',
  'sender-vote': 'An owner can supply one vote as the caller.',
  'message-recorded': 'The Safe has recorded this message.',
  'message-not-recorded': 'The Safe has no record of this message.',
  'handler-no-userops': 'This handler does not validate user operations.',
  'module-not-enabled': 'The handler is absent from the enabled modules.',
  'entrypoint-unverified': 'The expected EntryPoint could not be verified.',
  'userop-validation': 'Only fresh owner signatures for the operation are assessed.',
} satisfies Record<ActionRoute['reason'], string>
