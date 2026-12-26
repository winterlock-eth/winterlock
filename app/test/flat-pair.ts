// Only used by the local tests. Change a Safe on the test chain to
// 2-of-2 through its signed owner vote. No request can do this in the UI.
import { type Address, encodeFunctionData, hexToBytes, parseAbi } from 'viem'
import { derivation } from '../src/lib/derivation'
import { browserKeys, type Env, type Local, FLAT_VAULT_LOCK, requireNoPayment, signingState, stored } from '../src/lib/flat-owner'
import { recordStatelessThen } from '../src/lib/keylog'
import { contractSignature, encodeForCore, execCalldata, safeTx } from '../src/lib/safe'

export function pairTestSafe({ db, core }: Env, local: Local, second: Address) {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    await requireNoPayment(db)
    const k = browserKeys(await stored(db))
    if (k.tree || local.relayer) throw new Error('Expected a direct reusable test device.')
    const { chain } = local
    const { ctx, state: { owner, safe, nonce } } = await signingState(local, k)
    const add = safeTx({ to: safe, nonce, data: encodeFunctionData({
      abi: parseAbi(['function addOwnerWithThreshold(address,uint256)']),
      functionName: 'addOwnerWithThreshold', args: [second, 2n],
    }) })
    const intent = { ctx, safe: hexToBytes(safe), message: false, payload: encodeForCore(add) }
    const digest = await core.call<Uint8Array>('flatVoteDigest', intent)
    const envelope = await recordStatelessThen(
      db, core, { kind: 'flat', signer: 'device', publicKey: k.publicKey, type: k.type }, digest,
      { kind: 'flat-payment', chain, detail: safe },
      records => k.type === 'leanSphincs160'
        ? core.call<Uint8Array>('flatL160Vote', {
          entropy: hexToBytes(k.seed), publicKey: hexToBytes(k.key160!), keptNodes: hexToBytes(k.keptLeaves), ...intent, records,
        })
        : core.call<Uint8Array>('flatSignVote', {
          derivation: derivation(k.deviceDerivation), seed: hexToBytes(k.seed), publicKey: hexToBytes(k.publicKey),
          keptLeaves: hexToBytes(k.keptLeaves), ...intent, records,
        }),
    )
    await local.send(safe, execCalldata(add, contractSignature(owner, envelope)))
  })
}
