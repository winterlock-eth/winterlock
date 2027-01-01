# What can this Safe approve?

A grants committee has one classical signer, a transaction guard and a verified compatibility handler. The guard’s rules are unknown. Can the signer authorize a payment? Can the signer approve a message?

| Action | Result | Why |
| --- | --- | --- |
| Payment | Unknown | The guard can restrict the transfer. |
| Change Safe settings | Unknown | The same guard can restrict a transaction that calls the Safe itself. |
| ERC-1271 message | Classical keys can suffice | The handler checks owner signatures independently of the transaction guard. |
| ERC-4337 operation | Unavailable | This handler cannot validate user operations. |

This example assumes a threshold of one, a confirmed signing key and no modules. The result changes if a guard, module, handler or signer changes. The model describes approval at the snapshot block. It cannot establish successful execution, available keys, gas, nonce validity or control of a caller.

## Reading the result

Use `assessActions(report)` for the individual routes and `walletActions(report)` for a concise summary. The browser checks the address alone. Open each action to see which signatures and approvals were considered.

- **Classical keys can suffice** means at least one modeled path can meet the threshold with classical signatures, possibly alongside stored votes. This says nothing about whether anyone has compromised those keys.
- **PQ approval required** means a new post-quantum signature is necessary on every remaining path in scope. An unresolved alternative prevents this conclusion. A fresh-signature route can require PQ while the whole action stays unknown.
- **Already approved** means recorded approvals suffice for the supplied digest. **Depends on sender** means an owner can supply a vote by calling the Safe. Control of that address is a separate question.
- **Unknown** preserves missing evidence. **Unavailable** means all considered paths are absent or incompatible. An unavailable action earns no credit for PQ protection.

`state` records whether any route is modeled, all routes are unavailable or the result is unknown. `approval` gives the conclusion above. `withoutClassical` asks whether approval could proceed without fresh classical signatures. A two-of-two with one classical and one hash-based owner needs both for fresh signatures. An existing vote by the classical owner could let the hash-based owner finish alone. The field only applies to available or unresolved actions.

## Checking specific approvals

The optional `actionQuery` in `checkSafe` and `checkAddress` scopes reads to the top-level Safe. Either input can be omitted.

```ts
const report = await checkSafe(address, {
  client, chainId, service: null,
  actionQuery: {
    transaction: { action: 'payment', hash: safeTxHash, sender: executor },
    messageDigest: externalDigest,
  },
})
const { actions, approvalState } = authorizationInventory(report)
```

Supply the Safe transaction hash from the intended transaction, including its nonce. The caller labels it `payment` or `configuration`. The checker cannot verify that label or reconstruct the transaction from its hash. Both actions start with the same owner rules. A guard may apply different rules to each.

For that action, the checker reads `approvedHashes(owner, hash)` for each current owner. An owner who calls the Safe can fill one position with a prevalidated signature. A recorded vote by that owner counts only once. If no sender is supplied, the caller’s contribution stays unknown unless stored votes already suffice. The response includes credited owners, unread entries and the number of remaining positions. Failed reads stay unknown.

For ERC-1271, supply the external 32-byte digest. The handler wraps it as a typed Safe message bound to the chain and Safe address. The checker reads both owner approvals for the wrapped hash and `signedMessages` for the empty-signature path. The app requesting validation gets no automatic owner vote. The 1.3.0 and 1.4.1 compatibility handlers call as themselves. The standalone 1.5.0 handler passes the zero address. Nested Safe approvals need their own payloads and remain unresolved.

## Coverage and evidence

- The [Safe 1.3.0](https://github.com/safe-fndn/safe-smart-account/blob/v1.3.0/contracts/GnosisSafe.sol), [1.4.1](https://github.com/safe-fndn/safe-smart-account/blob/v1.4.1/contracts/Safe.sol) and [1.5.0](https://github.com/safe-fndn/safe-smart-account/blob/v1.5.0/contracts/Safe.sol) owner routes use the [fresh signature model](APPROVALS.md). Unverified signers, conditional grants and unknown handlers stay unresolved. The transaction guard affects owner transactions. Enabled modules add independent execution paths for payments, settings changes and messages: a module can have the Safe record a message, which the handler then accepts with an empty signature. So an enabled module leaves each of these unresolved unless another route already decides it. A module guard applies to module execution in 1.5.0. The checker does not interpret guard code or infer module permissions.
- Message support requires a matched [1.3.0 handler](https://github.com/safe-fndn/safe-smart-account/blob/v1.3.0/contracts/handler/CompatibilityFallbackHandler.sol), [1.4.1 handler](https://github.com/safe-fndn/safe-smart-account/blob/v1.4.1/contracts/handler/CompatibilityFallbackHandler.sol) or [1.5.0 handler](https://github.com/safe-fndn/safe-smart-account/blob/v1.5.0/contracts/handler/CompatibilityFallbackHandler.sol) paired with its release, or one of the pinned Safe4337Module handlers. Both modules inherit the older message handler. This function works independently of module enablement. A matched [DefaultCallbackHandler 1.1.1](https://github.com/safe-fndn/safe-smart-account/blob/v1.1.1/contracts/handler/DefaultCallbackHandler.sol) supports only token callbacks. Message and user operation validation are unavailable through it.
- [Safe ERC-4337](https://docs.safe.global/advanced/erc-4337/4337-safe) requires Safe 1.4.1 or later and the same module as handler and enabled module. A Safe4337Module paired with Safe 1.3.0 leaves both message and user operation validation unknown. The checker verifies the expected EntryPoint runtime. Only fresh owner signatures are modeled for operations. The operation has its own digest, validity interval and validation rules. Transaction approvals never carry over. Bundler acceptance and execution remain unassessed.

The [deployment registry](https://github.com/safe-global/safe-modules-deployments/tree/7138fe430b5c9fc43b0b7dce28a5888c97347578/src/assets/safe-4337-module) supplies addresses. [Pinned hashes](src/lib/safe4337.ts) for [0.2.0](https://github.com/safe-global/safe-modules/blob/d5de32548c968533ace53f514fd8ce2d276c1a27/4337/contracts/Safe4337Module.sol), [0.3.0](https://github.com/safe-global/safe-modules/blob/5931a275c9f8638cb8c62b366744f4c9fd72533d/modules/4337/contracts/Safe4337Module.sol) and their EntryPoints were observed at Ethereum block 26665419 and Gnosis block 49871946. Other networks stay unverified for these deployments. The [runtime fixtures](test/vectors/safe4337.json) use Ethereum bytecode. Run `npm test` for offline cases and `npm run test:runtimes` for read-only checks of current finalized deployments, including `SUPPORTED_ENTRYPOINT()`.
