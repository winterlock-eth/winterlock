// A site's message as the wallet reviews and signs it, in a module of its own: the phone's request
// (signer-request.ts) reads it too, and must not load the site listener (flat-dapps.ts) for it.
import { type Hex, getTypesForEIP712Domain } from 'viem'
import { type MessageCheck, type MessageView, checkTypedAccounts, personalBytes, personalMessage, typedMessage } from './dapp-message'
import { CODE, RpcFail, USER_REJECTED, printable } from './dapp-rpc'
import type { FlatAccount } from './flat-owner'

export type SiteMessage = {
  method: 'personal_sign' | 'eth_signTypedData_v4'
  hash: Hex
  body: string
  permit: boolean
  view?: MessageView
  check?: MessageCheck
}

/** Use the same decoder as the side panel. Never display a truncated
 * message, sign a bare hash, or accept a typed request for another network. */
export function flatSiteMessage(wallet: Pick<FlatAccount, 'safe' | 'owner'>, chain: number, method: string, params: unknown): SiteMessage {
  if (method !== 'personal_sign' && method !== 'eth_signTypedData_v4')
    throw new RpcFail(CODE.unsupported, 'The local wallet supports only personal_sign and eth_signTypedData_v4.')
  if (!Array.isArray(params) || params.length !== 2)
    throw new RpcFail(CODE.params, 'Expected one message and the connected Safe.')
  if (method === 'personal_sign') {
    const { hash, view } = personalMessage(params, wallet.safe)
    const bytes = personalBytes(params, wallet.safe)
    if (!bytes.length || bytes.length === 32 || bytes.length > 2000)
      throw new RpcFail(CODE.params, 'Use a nonempty message of up to 2000 bytes. The local wallet refuses 32-byte hashes.')
    return { method, hash, body: view.text ?? view.hex!, permit: false, view }
  }
  const { hash, view } = typedMessage(params, wallet.safe, chain)
  const data = view.typed!.data!
  if (data.domain.chainId == null) throw new RpcFail(CODE.params, 'The local wallet requires a chainId in the typed domain.')
  // viem uses an explicit EIP712Domain if supplied. With an inferred
  // domain a string-valued chainId can be omitted from the signed hash.
  const fields = data.types.EIP712Domain ?? getTypesForEIP712Domain({ domain: data.domain })
  const chainFields = fields.filter(f => f.name === 'chainId')
  if (chainFields.length !== 1 || chainFields[0].type !== 'uint256' || data.primaryType === 'EIP712Domain')
    throw new RpcFail(CODE.params, 'The signed domain must include the local chainId as uint256.')
  const check = checkTypedAccounts({ wallet: true, accounts: [[wallet.safe, 'site'], [wallet.owner, 'owner']] }, data)
  if (check?.privately) throw new RpcFail(CODE.rejected, USER_REJECTED)
  if (check?.refused) throw new RpcFail(CODE.params, check.told ?? check.refused)
  const raw = JSON.stringify(data, null, 2)
  if (raw.length > 8000) throw new RpcFail(CODE.params, 'The typed request is too large to review.')
  return { method, hash, body: raw.split('\n').map(line => printable(line, 8001)).join('\n'), permit: !!view.typed?.permit, view }
}
