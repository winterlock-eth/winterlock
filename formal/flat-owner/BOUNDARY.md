# Can Winterlock leave policy to the account?

**Yes for account-specific choices, provided every route that consumes an approval enforces them.** Winterlock can return the same verified facts to a personal Safe that accepts a scheme and a treasury that forbids it. The two accounts make different decisions. A wallet preview can save a signature when the treasury would decline. A preview cannot enforce the treasury's rules.

**Keep the permanent owner independent of guard addresses, policy versions and algorithm preferences of individual accounts.** Keep credential permissions, revocation, verifier admission and the signed meaning of the request in the owner. The signature scheme and the account protocol still have to fit together. An arbitrary field called “nonce” is insufficient.

The [Solidity candidate](SOLIDITY.md#optional-transaction-guard) implements the transaction part of this split for a restricted Safe signature format. It shares the parser and uses the exact live row during the guard callback. A proof of that optimization against both Safe implementations remains open.

## Suggested split

| Component | Responsibility |
|---|---|
| Signing device | Recognize the intended protocol before using a restricted key. Persist the WOTS reservation before disclosure. |
| Winterlock owner | Verify the actual signature and its live registration, account scope, chain, purpose, digest and key restrictions. Return facts about that approval. |
| Account integration | Obtain the real account, transaction digest and nonce from the protocol. Check that the protocol meets the profile's requirements. Handle the relevant signature format. |
| Safe guard or another account's contract | Decide what counts under the current policy and enforce it on every counted approval. An explicit permissive policy is possible. |
| Wallet | Preview the selected credential against the current account rules, show uncertainty and help the member pick another eligible credential before signing. |

There is no need for a policy registry in the owner. The owner still knows the account identity for scope and replay protection. An owner that accepts any arbitrary verifier based on a caller's assertion about its properties would lose that protection. Tie requirements to reviewed profile IDs. The experiment retains the existing reusable and one-time classes. It does not yet generalize the WOTS index formula to arbitrary nonce schedules.

## Two different reads

This split uses a stored history commitment as the baseline. The [event-only variant](HISTORY.md) replaces it with the live registration reference and checks the links at the consumer. It changes how a strict account authenticates ancestry. The guard and preview requirements are the same.

1. **Unsigned description.** Read the proposed registration's verifier ID, role and authorization-history commitment. A policy-aware wallet can ask the consumer what it would do with those facts. The description cannot authorize anything. The model's preview isolates policy evaluation and can succeed for a revoked verifier or invalid signature. Check eligibility and actual account state separately.
2. **Verified facts.** The account calls its known owner on the actual demand and approval. Only successful verification returns facts, including owner, chain, account, purpose, digest, nonce if present, exact profile and the row's history commitment. A consumer requiring history verifies the supplied facts against that commitment. Obtain this result during validation. Never accept a cached report or a report supplied by a relayer as proof.

For a new account the second call can be direct. For a Safe, the [ERC-1271](https://eips.ethereum.org/EIPS/eip-1271) return value alone cannot convey the report. One integration can use ordinary owner validation followed by a guard that re-reads verified facts for the same transaction and exact counted signatures. This may duplicate expensive verification. A cheaper authenticated lookup would need a separate proof that the returned metadata describes exactly the votes Safe counted. A profile label in the envelope alone does not establish that.

For a legacy caller unable to establish the required nonce behavior, decline restricted approvals. A Safe-specific adapter could establish the Safe transaction semantics without knowing that Safe's algorithm preferences. Do not expose a generic successful ERC-1271 result for an unrecognized restricted use and hope the consumer will check more fields. The model takes protocol capability as an **integration assumption**. It does not discover or authenticate arbitrary account implementations.

## A wallet preview is useful before signing

1. Read the account, active validation route, guard if present, threshold, nonce, and profile information at one block. Identify the policy version or code and state the preview covered. An unfamiliar guard may offer no preview interface.
2. For a known policy interface, query it with the real proposal, proposed signer identities and credential descriptions. If a policy depends on co-signatures or the executor, report “unknown” until those inputs are known. If a required policy cannot be checked, do not claim approval. A policy refusal should allow choosing another key without spending a WOTS leaf.
3. Simulate balance changes separately. The [existing wallet simulation](../../app/src/lib/balance-changes.ts) substitutes a threshold of one, the proposed nonce and an approved-hash stand-in from the first owner, and zeros the refund fields. This can change the guard's inputs. A failure under the stand-in may say nothing about the real approval, and a success cannot certify it.
4. Sign only on the real device. Re-evaluate the exact proof and policy when the account consumes it. A guard rejection can undo the Safe transaction on chain. It cannot retract a WOTS signature already released. Never restore a spent leaf because execution failed.

An invalid contract signature passed to ordinary execution stops at Safe's signature check. Both [Safe 1.4.1](https://github.com/safe-global/safe-smart-account/blob/v1.4.1/contracts/Safe.sol#L160-L183) and [Safe 1.5.0](https://github.com/safe-global/safe-smart-account/blob/v1.5.0/contracts/Safe.sol#L134-L157) check signatures before invoking the transaction guard. For a known safe-to-preview policy, a separate read-only query gives the wallet a clean pre-signing signal without implementing a dummy-signature exception in production.

## Which paths need enforcement?

| Path | Enforcement point |
|---|---|
| Ordinary Safe transaction | Transaction guard evaluating the same threshold prefix as Safe, including the actual signer types and the original transaction nonce. Safe has already incremented its nonce when the guard runs. |
| Safe message | A policy-aware [message validation route](https://github.com/safe-global/safe-smart-account/blob/v1.5.0/contracts/handler/CompatibilityFallbackHandler.sol#L65-L76). Include pre-approved messages if the policy covers them. WOTS messages already fail inside the owner. |
| Module execution | Separate module controls where supported, such as the [1.5.0 module guard](https://github.com/safe-global/safe-smart-account/blob/v1.5.0/contracts/base/ModuleManager.sol). Exclude unprotected routes from any claim of account-wide enforcement. |
| Other account | Its own mandatory validation logic, with an authenticated consumer demand and compatible protocol. |

An account-wide requirement also needs governance for changing guards, handlers, modules and policies. If a route cannot supply evidence for an approval type, a strict policy must reject it or explicitly define another acceptable proof. Guard discovery by a wallet establishes none of these guarantees.

## Evidence and scope

- [Owner](Flat/Boundary/Owner.lean) has no account policy input. A verified report refers to an authorized active registration. Messages cannot produce one-time reports.
- [Consumer](Flat/Boundary/Consumer.lean) proves that for the modeled sequential protocol the separate decision equals the [integrated reference](Flat/Agile/Machine.lean) for every policy and input. Unestablished nonce semantics always exclude one-time approvals. A strict acceptance still requires the actual authorization history under the existing hash-binding assumption.
- [Guard](Flat/Boundary/Guard.lean) proves the same execution verdict for every modeled threshold and vote list, with one shared snapshot and the same decoded votes. Each counted approval must have policy evidence. This proof assumes trusted owner resolution, the same statement and decoding at both layers, and that all votes in scope use this report interface. It does not prove a real Safe parser, guard installation or a real account's nonce discipline.
- [Examples](Flat/Boundary/Examples.lean) exhibit differing preview and execution verdicts, an unsupported protocol, and a treasury approval that passes owner validation and fails the required external policy. Without the guard it counts.
- [Forge tests](../../contracts/test/integration/SafePolicyBoundary.t.sol) use real local Safe 1.4.1 and 1.5.0 deployments with a test-only owner and guard. A canonical one-owner bundle identifies the profile in a fixture table. Invalid placeholders fail with GS024. Policy changes and profile mismatches stop execution without advancing the nonce. A reusable Safe message still validates independently of the transaction guard. These tests establish call ordering and scope, and do not implement a production verifier or multi-owner decoder.

Run from the repository root.

~~~sh
(cd formal/flat-owner && python3 check.py)
(cd contracts && forge test --isolate --match-path test/integration/SafePolicyBoundary.t.sol)
~~~
