# How many keys can meet the owner threshold?

Alice and a committee own a 2-of-2 Safe. Alice also sits on the committee with Bob. Can Alice supply both approvals?

| Committee | Parent | Fresh signature result |
|---|---|---|
| 1-of-2, Safe 1.4.1 | 1.4.1 | Alice alone can supply separate signatures for both positions. |
| 2-of-2, Safe 1.4.1 | 1.4.1 | The same key still appears twice. The committee also needs Bob. |
| 1-of-2, Safe 1.5.0 | 1.4.1 | The parent supplies bytes, which the child's standard handler cannot validate through that interface. |

Assume the matching compatibility handler on each child, usable keys and no previous approvals. Run `npm test --prefix exposure` after installing the browser package to exercise nested approval cases.

## Which interface does each Safe call?

| Parent | Contract owner must answer | Child 1.3.0 | Child 1.4.1 | Child 1.5.0 |
|---|---|---|---|---|
| [1.3.0](https://github.com/safe-fndn/safe-smart-account/blob/v1.3.0/contracts/GnosisSafe.sol#L269) | `isValidSignature(bytes,bytes)` · `0x20c13b0b` | Supported | Supported | Incompatible |
| [1.4.1](https://github.com/safe-fndn/safe-smart-account/blob/v1.4.1/contracts/Safe.sol#L315) | `isValidSignature(bytes,bytes)` · `0x20c13b0b` | Supported | Supported | Incompatible |
| [1.5.0](https://github.com/safe-fndn/safe-smart-account/blob/v1.5.0/contracts/Safe.sol#L270) | `isValidSignature(bytes32,bytes)` · `0x1626ba7e` | Supported | Supported | Supported |

The matrix assumes [verified runtimes](RUNTIMES.md) and a child singleton matching its compatibility handler release. Both older handlers accept a 32-byte digest by encoding it as bytes. The child's ECDSA owners sign the Safe message hash. The data the child forwards to its own contract owners varies by release.

| Child handler | `routes[].nested.contractPayload` | What the next contract receives |
|---|---|---|
| [1.3.0](https://github.com/safe-fndn/safe-smart-account/blob/v1.3.0/contracts/handler/CompatibilityFallbackHandler.sol#L25-L63) | `original-bytes` | Original input bytes, or `abi.encode(digest)` for a hash request |
| [1.4.1](https://github.com/safe-fndn/safe-smart-account/blob/v1.4.1/contracts/handler/CompatibilityFallbackHandler.sol#L25-L34) | `safe-message-data` | Encoded typed message data bound to the child Safe |
| [1.5.0](https://github.com/safe-fndn/safe-smart-account/blob/v1.5.0/contracts/handler/CompatibilityFallbackHandler.sol#L66-L76) | `safe-message-hash` | The child's 32-byte Safe message hash |

For example, a 1.5.0 Safe can ask a 1.3.0 child to validate a hash. The child then calls its contract owners with bytes. A 1.5.0 grandchild using its standard handler cannot answer that call.

Missing, incompatible and unverified routes leave the nested position unclassified for the parent. They do not prove that no alternative exists. Prior approvals, empty signatures, module execution, policy restrictions and message-specific applications require separate evaluation.

## Reading the result

`approvalTrace(report)` is also available as `authorizationInventory(report).approvals`. Each path starts with an owner of the queried Safe. Later entries identify owners of nested Safes.

- `routes` records the request, interface, scope, dependencies and reason for each supported, conditional, incompatible or unknown step. A supported interface alone says nothing about the availability of the required signatures.
- `shared` identifies repeated credentials, management keys, delegates and verifier addresses with the paths on which they appear. A shared implementation alone cannot authorize a vote. Equal P-256 coordinates identify a repeated passkey across dedicated and shared signers. Their verifier behavior remains conditional.
- `singleCredentialQuorums` lists individual signing keys that can structurally meet the root threshold. At each Safe, a credential counts once for each owner position it can satisfy. Only credentials meeting that Safe's own threshold propagate to its parent. The calculation includes observed ECDSA keys, the direct ECDSA route of delegated accounts and recognized standard owners with known verifiers and no extra frame module. It excludes unconfirmed addresses, conditional permissions and unknown routes.
- An empty list cannot establish independence. Different keys can belong to one person or one device. The result always reports `independence: "unproven"`. The checker neither requests signatures nor establishes custody.

The default reader stops at three nested levels and ten Safe visits, including the root. Repeated visits can have different cycle boundaries. A separate cap of 2,048 displayed routes sets `truncated` if reached. A partial scan can reveal a repeated dependency while missing others.

## Winterlock flat members

The reader checks the exact proxy prefix, nonzero genesis material, deterministic member address and implementation runtime against Winterlock's [pinned manifest](https://github.com/winterlock-eth/winterlock/blob/48acddcf29a93ab4a29f1ec3f7e17047bce27803/contracts/flat-owner.json). That manifest describes a local candidate. Matching code carries no mainnet endorsement.

The genesis key establishes identity. It can be replaced as manager. For current approvals the reader checks [live rows](https://github.com/winterlock-eth/winterlock/blob/48acddcf29a93ab4a29f1ec3f7e17047bce27803/contracts/src/flat/FlatOwner.sol#L209-L220), profile activity, pinned verifier hashes and scope. The direct Safe requires transaction rights. A nested Safe requires message rights for its own owners. A manager grant alone supplies neither. One-time grants also have a nonce window and cannot authorize messages.

By default the checker probes row 0 and the first three slots of group 1, corresponding to the wallet's manager, device, tree and first team grant conventions. Callers can supply up to 16 additional unsigned 128-bit row indices. Row inspection is capped at 16 matching members per scan. Current rows can identify shared dependencies, but sparse rows, other profiles and management paths may still exist. Flat coverage remains partial and these credentials never establish a single-key quorum or a wallet-wide hash-based verdict.

The [fixture runtimes](test/vectors/flat-runtime.json) for FlatSafeOwner and LeanSphincsFVerifier were read from Sepolia at block 12370316 and matched the manifest hashes. The [tests](test/approval.test.ts) exercise scoped grants, verifier substitutions, inactive profiles and replacement managers. Public-key comparisons normalize Winterlock's root–seed order to the standard owner's seed–root order and keep schemes distinct.
