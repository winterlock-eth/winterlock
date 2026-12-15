# Forward execution

The [refinement theorem](../refinement/README.md) starts with a successful execution. A liveness theorem starts with input conditions and gas, constructs an execution, and establishes success. The results cover dispatch, all four mutations, both Safe signature methods, all 19 getters and the member constructor.

## Runtime

[Live.routes_checked](LiveDispatch.lean) checks a route for each of the 25 selectors in the pinned dispatcher. A fresh call on a covered fork with zero value, a matching selector and calldata length from 4 through `2^256 - 1` spends at most 228 gas reaching the selected entry. The entry pays for its own JUMPDEST. [The route checker](LiveSwitch.lean) accounts for each taken branch. To conclude success, `Live.succeeds` still requires a proof that the selected body halts in the remaining gas.

[Live.plan_succeeds](LivePlan.lean) supplies the body proof for `planHash()`. With the above conditions and at least 2,385 gas at implementation entry, an execution exists and every execution gives the same successful result. The budget allows a cold storage read. Proxy overhead and transaction costs are separate. [Views.planHash](../views/ViewPlan.lean) also identifies the returned word.

[LiveCode](LiveCode.lean) handles EXTCODEHASH on warm and cold accounts, including the warm access after a code size check. The following sufficient bounds cover the implementation frame, including its child calls. The proxy and transaction need their own gas.

| Call | Gas | Forward result |
| --- | ---: | --- |
| Six permission constants | 305 | [Exact ABI mask](../views/ViewFlags.lean) |
| `planHash()` | 2,385 | [Stored plan hash](../views/ViewPlan.lean) |
| `era()` | 2,400 | [Current era](../views/ViewPlan.lean) |
| `retired(bytes32)` | 3,100 | [Retirement flag](../views/ViewRetired.lean) |
| `head(uint64)` | 7,300 | [Current group digest, epoch and write count](../views/ViewHead.lean) |
| `profileOf(bytes32)` | 13,800 | [Six stored profile fields](../views/ViewProfile.lean) |
| `active(bytes32)` | 41,000 | [Activity flag including missing or changed code](../views/README.md#group-and-profile-storage) |
| `rowAt(uint128)` | 45,000 | [Current row or nine zero words](../views/README.md) |
| `configureDigest` | 51,000 | [Profile identifier and enable flag](../views/ViewConfigureDigest.lean) |
| `approvalDigest` | 53,300 | [Six-word vote](../views/ViewApprovalDigest.lean) |
| `retireDigest` | 61,000 | [Group and current epoch](../views/ViewRetireDigest.lean) |
| `editDigest`, `resetDigest` | 91,100 | [Both roles and the corresponding group head](../views/ViewGrant.lean) |
| `retireGroup` | 3,410,000 | [Group writes and manager checks](../progress/README.md) |
| `configure` | 3,700,000 | [Enable or retire a profile](../catalog/README.md) |
| Either `isValidSignature` | 4,000,000 | [Correct magic word and unchanged storage](../votes/README.md) |
| `edit` | 7,500,000 | [Delete, install a reusable credential or install a tree](../actions/README.md#editing-a-row) |
| `reset` | 7,500,000 | [Cooperative replacement of the book](../actions/README.md#resetting-the-book) |

These proofs construct success and prove determinism under method-specific input, storage, code and callee conditions. The [five digest getters](../views/README.md#signing-digests) return the exact 32-byte statements for canonical field widths even if the signer row is stale. The bounds above do not establish a minimum gas cost or characterize every accepted calldata encoding.

## Creation

[InstallJumps](InstallJumps.lean) proves that each certified jump into the constructor prefix still targets an instruction boundary after appending the implementation and arguments. [InstallExact](InstallExact.lean) checks all 27 entries and transfers structured exact-gas execution to the raw EVM. The generator shares the pinned execution semantics and checks jump validity with the constructor's extended abstract stack rules.

`installs_exact` combines this transfer with [creation and settlement](../creation/README.md). Given a successful structured walk within a budget and 9,000 additional gas for code deposit, it proves installation of the expected proxy and initial storage with a lower bound on remaining gas. [Member.build_install](../construction/README.md) proves the walk exists under the stated input conditions. The 595,000-gas allowance includes deposit.
