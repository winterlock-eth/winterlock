# Compiled guard fixtures

Not covered for the current FlatSafeOwner runtime: the guard is not deployed at first launch, and these checks and the `--guard` option of check-proxy.py are out of the pipeline. The text below describes the earlier runtime.

[check-guard.py](../check-guard.py) builds the actual [FlatTransactionGuard](../../../contracts/src/flat/FlatTransactionGuard.sol) in a temporary project using the repository's [Forge settings](../../../contracts/foundry.toml). The build uses the six Safe source files imported transitively from the pinned 1.5.0 submodule commit. It needs no Safe deployment or Safe release artifacts.

Run from the repository root with Forge and Solidity 0.8.28 installed. The last command also requires the owner-evm dependencies built by the [proof workflow](../../../.github/workflows/check-proofs.yml).

```sh
git submodule update --init --depth 1 contracts/lib/safe-smart-account-v1.5.0
python3 formal/flat-owner/check-guard.py
python3 formal/flat-owner/check-guard.py --lift
```

With a local Safe checkout containing the pinned commit, use `--safe-root PATH` instead of initializing the submodule. The checker reads the blobs at the gitlink revision. Forge runs offline and the script never broadcasts.

### Combined transaction check

After building the [implementation dependencies](../implementation/README.md#run-locally), run the CI check from the repository root with the pinned Safe submodule initialized.

```sh
python3 formal/flat-owner/check-proxy.py --implementation --guard
```

This checks the implementation and both standalone guard lifts. It keeps the fresh owner modules available until each guard has separately passed its certificate, axiom, selector and byte comparisons. It then links the missing owner modules into each temporary guard build and checks the combined results. The owner and guard do not have to be lifted twice.

[combined_history](CombinedHistory.lean) covers a member proxy with the 256-link policy. [combined_current](CombinedCurrent.lean) covers a direct owner with a zero cap. Both return [Outcome](Combined.lean), which includes the exact parser result, successful threshold check, distinct owner count and a [counted observation](../implementation/guard/BUNDLE.md#from-safes-signature-calls-to-counted-observations) per signature. Each observation contains the returned magic, live row and stamp, history root and internal evidence decision.

These theorems retain the Safe dispatch and order assumptions, the matching immutable and storage snapshot, the two Safe getter answers, code hash binding, and the owner representation and verifier assumptions. The member route adds implementation, depth and relay bounds for signature validation and both row getters. Connecting an approved evidence suffix to the registration history still needs the separate [reference conditions](../implementation/guard/BundlePolicy.lean).

## What is pinned

The [local fixture](CheckGuard.s.sol) deploys two 5,343-byte guard images. Each Safe address is a synthetic twenty-byte value. The runtime hashes identify the candidate [member and direct owner](../../../contracts/flat-owner.json).

| Mode | Safe address bytes | Trusted runtime | Link cap |
| --- | --- | --- | ---: |
| History | `0x11` repeated | FlatMember | 256 |
| Current | `0x22` repeated | FlatSafeOwner | 0 |

Solidity places the Safe address in six PUSH32 operands, the trusted runtime hash in two and the cap in four. The checker resolves each immutable by name through the compiler AST, checks every offset and width, reconstructs the runtime from the template and compares every byte with the deployment. SHA-256 pins cover the template and each instantiated image. Negative checks flip a byte in each occurrence and one byte outside the immutable operands. The initial allowlist lives in storage and is exercised by calls in the fixture.

Both fixtures run preview tests. They cover the current transaction fact, empty and partial evidence, the supplied order, the final history root, denied authority and acceptance facts, and the 256-link maximum and 257-link rejection. These are local examples and supply no deployment approval.

## What Lean proves

With `--lift`, Blanc generates a fresh certificate for **each** exact runtime. The checker compares both selectors to Forge, the complete Lean byte array to the local deployment and the axiom dependencies to the proof workflow’s allowlist.

[PreviewHistory](PreviewHistory.lean) and [PreviewCurrent](PreviewCurrent.lean) start from a fresh EVM frame on a covered fork with the corresponding code, selector `0xc767819d` and canonical evidence offset 96. If execution succeeds and returns the 32-byte ABI word one, [the policy model](../implementation/guard/README.md) returns `some true` for the supplied profile, history root, evidence slice and initial storage mappings. The calldata can contain bytes after that slice. For each fact the permission test reads the low byte of storage at slot `keccak256(abi.encode(fact, uint256(0)))` on the current target. Historical facts additionally use the complete cutoff word at slot `keccak256(abi.encode(fact, uint256(1)))`.

* [Entry](PreviewEntry.lean) derives the argument words, 64-bit length bound and calldata coverage. [Gate](PreviewGate.lean) connects the ABI boolean return to the internal result and checks the nonzero role-5 fact and its permission. Both fixtures use this proof. The zero-cap path also requires an empty slice.
* [Bounds](PreviewBounds.lean) proves the history slice contains 1 through 256 whole links. [Link](PreviewLink.lean) follows the checked additions, slicing and four calldata loads per link. [Permit](PreviewPermit.lean) and [Cutoff](PreviewCutoff.lean) check every authority and every nonzero acceptance against both initial mappings. A cutoff of zero disables the height limit. Every other cutoff is exclusive.
* [Hash](PreviewHash.lean) and [Date](PreviewDate.lean) derive each nonzero registration digest and dated history root from the compiler’s memory writes and KECCAK256 instructions. [Loop](PreviewLoop.lean) proves the scan advances by 128 bytes, starts with both accumulators zero and compares the final history root with the supplied root. It accounts for 96 bytes of link memory and 192 + 160 bytes of hashing workspace per iteration.

### Transaction hook

[Hook.checkTransaction](HookCheck.lean) starts at PC 0 with `checkTransaction` selector `0x75f0bb52`, a fresh frame, the corresponding pinned image and a covered fork. Given successful execution, the theorem checks the caller and recovers the signatures argument. The parser uses two external assumptions.

* [Replies](HookGetter.lean) constrains successful Safe getter answers on the initial storage snapshot to the ABI words for the incremented nonce and the threshold. The nonce increment must fit in one word. It supplies neither a call nor its success.
* The fixed headers fit in the signatures argument, as required by both Safe releases before the hook. A positive threshold, membership, signer ordering and successful signature validation belong to the separate [Safe acceptance premise](../implementation/guard/BUNDLE.md).

[Entry](HookEntry.lean), [Decode](HookDecode.lean) and [Copy](HookCopy.lean) follow the dispatcher and ABI validators, including the memory allocation for the transaction data. [Getter](HookGetter.lean) proves both successful STATICCALLs to the immutable Safe with exact four-byte selectors, reads the returned words and follows the checked subtraction of one.

[Walk](HookWalk.lean) proves the guard and Safe projections return the same list of exactly threshold votes. Each [header](HookHeader.lean) uses contract mode, a canonical owner and the next contiguous offset. The cursor ends exactly at the signatures length. [Part](HookPart.lean) recovers a successful internal `_count` invocation for each envelope with its owner, calldata location, length and original transaction nonce. [Pin](HookPin.lean) derives nonempty code and the immutable runtime hash at that invocation using the [shared code instructions](../implementation/retire/PresenceInstructions.lean). The checker reads both constants from the verified deployment. The result concerns the code observed by the guard. Identifying that code with the image used for signature validation requires the separate stability and hash binding premises.

[Fields](HookFields.lean), [Split](HookSplit.lean) and [Transaction](HookTransaction.lean) follow the shared Solidity envelope decoder inside `_count`. They check the 128-bit row, transaction lane 0 or 1, proof length at most 32,768 and nonce at envelope offset 352. This part ends at PC `0x0b38` with the row and the exact evidence location and length on the stack, before the call to `rowAt`. [Hook.parsed](HookParsed.lean) identifies the EVM code hash with the hash of the same byte list using Jaune’s Keccak equivalence proofs. It exports [Bundle.Parsed](../implementation/guard/BundleFields.lean) for the [threshold theorem](../implementation/guard/BUNDLE.md).

### Live row and policy

[hook_history](PreviewHistory.lean) and [hook_current](PreviewCurrent.lean) extend the successful hook result through every row call and internal preview. They share the [same preview proof](PreviewGate.lean) as the external ABI. The calldata region and free memory pointer now come from the actual execution.

* [Reply](HookReply.lean) derives a successful STATICCALL to the counted owner with exactly `rowAt(uint128)` and the decoded row number. [Rows](HookComplete.lean) assumes the successful response has 288 bytes with the live profile at offset 0 and stamp at offset 192. The premise concerns only the threshold headers, in frames preserving the initial storage and every initially nonempty code image. [Views.memberAnswers and Views.directAnswers](../implementation/views/ViewMember.lean) discharge it from the pinned member and direct executions respectively, under the [deployment and forwarding assumptions](../implementation/views/README.md).
* [Allocation](HookAlloc.lean) and [row decoding](HookRow.lean) follow the compiler’s 128-byte row and 192-byte key allocations, nested pointer and field reads. [Approval](HookApprove.lean) excludes a zero stamp and passes the decoded profile, root and exact evidence to the internal preview. In history mode [Root](HookRoot.lean) proves the successful call to `historyRoot(uint128)` with the same owner and row. It checks the response under the corresponding history getter premise, preserves the profile and uses the returned word. Current mode supplies zero and requires no history getter. The guard checks the result before returning from `_count`.
* [The loop invariant](HookComplete.lean) preserves storage and every initially nonempty code image across the Safe getters, row calls and internal previews. For each remaining vote it tracks address space for 608 bytes of row decoding, 32 bytes for the history root, 128 bytes of transaction hashing and at most 256 links at 448 bytes apiece. The ABI decoder’s 64-bit bounds and the Safe header-length check suffice for this arithmetic. The invariant supplies no gas guarantee.
* [Parsed.verified](../implementation/guard/BundleFinish.lean) supplies the hook and getter inputs to the vote theorem. The deployment must match the pinned Safe, runtime digest, cap and initial permissions. It must identify Safe’s owner observation with the nonempty image present at hook entry and relate the live responses to those owner states.

The theorems establish soundness of returned approvals. They do not prove availability, classify every false return or revert, or cover another immutable tuple. The policy implication additionally requires the live transaction, stamp history, binding and allowlist premises in [GuardReference](../implementation/guard/GuardReference.lean). Safe dispatch, call-frame provenance, receipt provenance and guard installation on an account remain external.

## Local gas comparison

From `contracts`, run the following command on commit `0aada58a` and the dated-history branch using the same Forge settings and fixture keys.

```sh
forge test --offline --match-path test/flat/FlatSafe.t.sol --match-test test_compare_identical_payment_with_three_guard_settings -vv
```

| Call | Safe 1.4.1 before → after | Safe 1.5.0 before → after |
| --- | ---: | ---: |
| Device install | 601,672 → 626,620 | 601,708 → 626,656 |
| Tree install | 417,239 → 442,182 | 417,359 → 442,302 |
| Unguarded payment | 214,962 → 214,962 | 213,525 → 213,525 |
| Current-only payment | 237,169 → 237,183 | 235,726 → 235,740 |
| Three-link history payment | 252,521 → 264,391 | 251,077 → 262,947 |

These are local call gas observations. History evidence grows by 32 calldata bytes per link. Transaction intrinsic gas, network fees and worst-case deployment limits require separate measurements.
