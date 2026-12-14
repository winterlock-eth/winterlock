# Creation of a FlatMember

[Member.deployed](InitResult.lean) starts at Jaune's `processCreateMessage`. If a zero-value creation with the specified image succeeds on a covered fork, the member has the exact 45-byte proxy code, the supplied reusable profile, and the initial manager in row zero. The [postcondition](InitMember.lean) covers the entire storage image. It also supplies the invariant used by [All.advance](../refinement/README.md) for the selected reads.

The arguments are the pinned implementation address, six profile words and a key commitment. The theorem covers all inputs of those widths. It requires separation of the 16 written slots modulo the EVM word size and the [local conditions](InitStorage.lean) for the requested reads. These include consistent scheme naming and separation of untouched observations from the initialized slots. It derives the narrower address widths, the reusable flag, profile code checks, nonzero material, registration stamp and empty storage at the start of creation.

## How the proof works

1. [Settlement](InitSettlement.lean) recovers the raw execution from a successful creation and proves that a returned proxy could pay its code-deposit charge.
2. [The constructor lift](Local/Lift.lean) checks the first 3,033 bytes and permits an arbitrary [suffix](Local/Suffix.lean). [The image](Local/Interop.lean) appends the checked 14,407-byte implementation and the constructor arguments. CODESIZE and CODECOPY operate on this full image.
3. [Dispatch](InitFront.lean), [argument decoding](InitDecode.lean) and [profile checks](InitProfile.lean) connect the ABI bytes to the six descriptor writes and the plan in memory.
4. [The initial book](InitEnd.lean) binds the plan, first group head and bootstrap fact to the manager stamp. [The storage proof](InitComplete.lean) includes the high bits of the packed words and establishes zero everywhere else.
5. [The return path](InitReturn.lean) proves the exact proxy bytes. [Deposit](InitDeposit.lean) installs them for 9,000 gas and preserves the constructor's storage.

## Reproducing the check

Run `python3 formal/flat-owner/check-proxy.py --implementation` with the [proof dependencies](../README.md#run-locally). The checker compares the fresh Forge creation object against the selected deployment prefix and the implementation bytes. It compares all 17,696 bytes of the example, including the ABI words, with the creation image exported from Lean.

The pinned Blanc generator loses the constant destination of a jump after a left shift followed by a right shift. [generate.py](generate.py) adds constant folding for SHL and SHR in a separate namespace for the constructor. Lean checks the two additional soundness cases, all 27 entry points and suffix extension. The runtime checker and the dependency checkout stay unchanged. The generator can propose a tree but cannot establish a theorem by itself.

## Settlement in both directions

[creation_iff](InstallSettlement.lean) relates successful installation with a requested gas reserve to a successful raw execution with that reserve plus 9,000 gas. The deposit is exactly 200 gas per byte of the 45-byte proxy. [raw_clean](InstallClean.lean) derives the absence of an error from the supported instructions on a successful constructor path. The forward direction still needs a proof that raw execution reaches a normal halt within its budget.

## Limits

The proof starts with a creation message containing the selected code. It does not derive that message from a factory, predict a CREATE2 address or guarantee deployment succeeds for a given gas allowance. AdminOwner's shorter creation proof also gives a sufficient gas budget. This constructor checks external code and can reject a profile or the implementation. The example deployment exercises success locally. Code identity at future calls, verifier interpretation, receipt logs and device behavior remain separate obligations.
