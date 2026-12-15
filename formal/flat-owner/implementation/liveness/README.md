# Forward execution

The [refinement theorem](../refinement/README.md) starts with a successful execution. A liveness theorem starts with input conditions and gas, constructs an execution, and establishes success. The following results cover dispatch, one complete getter, group retirement, both Safe signature methods and the full member constructor.

## Runtime

[Live.routes_checked](LiveDispatch.lean) checks a route for each of the 24 selectors in the pinned dispatcher. A fresh call on a covered fork with zero value, a matching selector and calldata length from 4 through `2^256 - 1` spends at most 209 gas reaching the selected entry. The entry pays for its own JUMPDEST. [The route checker](LiveSwitch.lean) accounts for each taken branch. To conclude success, `Live.succeeds` still requires a proof that the selected body halts in the remaining gas.

[Live.plan_succeeds](LivePlan.lean) supplies the body proof for `planHash()`. With the above conditions and at least 2,385 gas at implementation entry, an execution exists and every execution gives the same successful result. The budget allows a cold storage read. Proxy overhead and transaction costs are separate. This result establishes success and determinism only.

[LiveCode](LiveCode.lean) handles EXTCODEHASH on warm and cold accounts, including the warm access after a code size check. [Live.retire_succeeds](../progress/README.md) constructs a successful group retirement with 3,410,000 gas at implementation entry under explicit input, storage and verifier conditions. [Profile changes](../catalog/README.md) succeed with 3,700,000 gas under the corresponding conditions for enabling or retiring a profile. [Vote.succeeds](../votes/README.md) constructs both types of successful signature response with 4,000,000 gas at implementation entry. The remaining forward proofs cover `edit` and `reset`.

## Creation

[InstallJumps](InstallJumps.lean) proves that each certified jump into the constructor prefix still targets an instruction boundary after appending the implementation and arguments. [InstallExact](InstallExact.lean) checks all 27 entries and transfers structured exact-gas execution to the raw EVM. The generator shares the pinned execution semantics and checks jump validity with the constructor's extended abstract stack rules.

`installs_exact` combines this transfer with [creation and settlement](../creation/README.md). Given a successful structured walk within a budget and 9,000 additional gas for code deposit, it proves installation of the expected proxy and initial storage with a lower bound on remaining gas. [Member.build_install](../construction/README.md) proves the walk exists under the stated input conditions. The 575,000-gas allowance includes deposit.
