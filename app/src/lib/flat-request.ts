// Local adapter for the same request parser used by the extension. Never
// accept Safe administration, arbitrary calldata, batches, or gas terms here.
import { type Address, type Hex, getAddress, isAddress, recoverAddress, zeroAddress } from 'viem'
import { plan, txFor } from './dapp'

export interface CoApproval {
  owner: Address
  signature: Hex
}

export function parseFlatRequest(raw: string, chain: number, safe: Address) {
  if (raw.length > 4096) throw new Error('Expected a single payment request.')
  const request = JSON.parse(raw)
  if (request?.method !== 'eth_sendTransaction' || !Array.isArray(request.params) || request.params.length !== 1 ||
      Object.keys(request).some(k => !['method', 'params', 'cosigner', 'signature'].includes(k)))
    throw new Error('Expected one eth_sendTransaction request.')
  const [tx] = request.params
  if (!tx?.from || tx.chainId == null || Object.keys(tx).some(k => !['chainId', 'from', 'to', 'value', 'data'].includes(k)))
    throw new Error('Specify the chain and sending Safe. Additional transaction fields are refused.')
  const intent = plan(request.method, request.params, undefined, { chain, safe, batches: false })
  if (intent.kind !== 'tx') throw new Error('Expected one payment.')
  const [payment] = intent.calls
  if (payment.data !== '0x' || payment.value <= 0n || payment.to === zeroAddress || payment.to === safe)
    throw new Error('Only a direct ETH payment is supported.')
  let approval: CoApproval | undefined
  if ('cosigner' in request || 'signature' in request) {
    if (typeof request.cosigner !== 'string' || !isAddress(request.cosigner) ||
        typeof request.signature !== 'string' || !/^0x[0-9a-f]{128}1[bc]$/i.test(request.signature))
      throw new Error('Expected an EOA co-signer and its 65-byte Safe typed data signature.')
    approval = { owner: getAddress(request.cosigner), signature: request.signature as Hex }
  }
  return { payment: (nonce: bigint) => txFor(intent.calls, nonce), approval }
}

export async function checkCoApproval(approval: CoApproval, hash: Hex) {
  if (await recoverAddress({ hash, signature: approval.signature }) !== approval.owner)
    throw new Error('The co-signature does not approve this exact Safe transaction.')
}
