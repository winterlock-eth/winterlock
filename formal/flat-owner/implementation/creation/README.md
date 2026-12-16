# Creation of a FlatMember

> **Port in progress (D17 contracts).** The constructor changed: `constructor(address implementation, bytes32 material)` checks the implementation's code hash against `FLAT_SAFE_OWNER_RUNTIME`, stores only the creation time in slot 0 and returns the 45-byte proxy followed by the 32-byte genesis key (77 bytes). The genesis plan, head, row and history root are computed by the implementation, not written. The image pipeline ([generate.py](generate.py), [Local/Interop.lean](Local/Interop.lean)) already follows the new creation code; the `Init*` proofs and the text below still describe the previous constructor and are ported separately.

[Member.deployed](InitResult.lean) starts at Jaune's `processCreateMessage`. If a zero-value creation with the specified image succeeds on a covered fork, the member has the exact 45-byte proxy code, the supplied reusable profile, and the initial manager in row zero. The [postcondition](InitMember.lean) covers the entire storage image. It also supplies the invariant used by [All.advance](../refinement/README.md) for the selected reads.

The arguments are the pinned implementation address, six profile words and a key commitment. The theorem covers all inputs of those widths. It requires separation of the 17 written slots modulo the EVM word size and the [local conditions](InitStorage.lean) for the requested reads. These include consistent scheme naming and separation of untouched observations from the initialized slots. It derives the narrower address widths, the reusable flag, profile code checks, nonzero material, a nonzero registration stamp, a nonzero dated history root and empty storage at the start of creation.

## How the proof works

1. [Settlement](InitSettlement.lean) recovers the raw execution from a successful creation and proves that a returned proxy could pay its code-deposit charge.
2. [The constructor lift](Local/Lift.lean) checks the whole 2,881-byte creation code (2,849 bytes of code and the 32-byte LEAN_SPHINCS_F ID it copies with CODECOPY) and permits an arbitrary [suffix](Local/Suffix.lean). [The image](Local/Interop.lean) appends the constructor arguments, the implementation address and the genesis key. The creation code embeds no runtime. CODESIZE and CODECOPY operate on this full image.
3. [Dispatch](InitFront.lean), [argument decoding](InitDecode.lean) and [profile checks](InitProfile.lean) connect the ABI bytes to the six descriptor writes and the plan in memory.
4. [The initial book](InitEnd.lean) binds the plan, first group head and bootstrap fact to the manager stamp. [The storage proof](InitComplete.lean) includes the high bits of the packed words and the final write to the row-zero history entry in mapping slot 7. It establishes zero everywhere else.
5. [The return path](InitReturn.lean) proves the exact proxy bytes. [Deposit](InitDeposit.lean) installs them for 9,000 gas and preserves the constructor's storage and logs.

## Bootstrap events

[Installed.logs](InitMember.lean) gives the complete event list of the successful creation frame after code deposit. The emitter is the new member address. The [first two events](InitBegin.lean) announce the era and admission. The [registration pair](InitApply.lean) uses the same event format as [edit](../edit/README.md#registration-logs).

| Event in order | Topics after the signature | Data |
| --- | --- | --- |
| `Reset` | Era 1, initial plan hash | Empty |
| `Configured` | Profile ID | ABI true |
| `Installed` | Manager stamp, zero predecessor | 128 bytes encoding the initial context, bootstrap authority, zero acceptance and block number |
| `Written` | Row zero, manager stamp | Six 32-byte words encoding profile ID, key commitment, three zeros and rights 3 |

[Installed.dated](InitMember.lean) identifies the first history root as the [date hash](../edit/Registration.lean) of zero, the manager stamp and the block number supplied by the EVM. The [event proof](InitRowEvents.lean) ties this same block number to the last word of the Installed payload. The manager stamp itself keeps the original preimage.

[Installed.replay_logs](InitMember.lean) identifies both stamp topics with the nonzero value from [replaying the genesis link](InitOpening.lean). It requires the initial plan hash at era 1 and the group digest at the first write of row zero. [Installed.journal](InitMember.lean) establishes the reference history and agreement of all live stamps with replay at creation. Exact event equality needs no assumption of hash uniqueness. Interpreting an opening as unique requires the journal model’s collision assumptions.

A creation frame may still be rolled back by its caller. Selecting committed creations, obtaining complete logs, keeping their chain order and deciding finality are separate obligations for a receipt consumer.

## Replay across member calls

[`Journal.initial`](InitJournal.lean) starts a replay invariant with the constructor’s genesis link, storage representation and code used to encode stamps. [`Journal.advance`](InitJournalStep.lean) proves each successful mutation updates those same facts. [`Journal.member_advance`](InitJournalMember.lean) proves that the member forwards the entire corresponding batch and has the resulting storage. `Invariant.frame` carries the invariant to the next call on the same chain and member, given continuity of the represented storage words.

The selected history supplies the plan hash at each new era and the group prefix digest at each new registration name. The proof derives the previous issuer stamp from the old journal and computes the newly installed stamp by replaying the extended journal. No new stamp or post-state representation is an input. An edit that installs or replaces a credential adds one link. Reset adds one release and acceptance link. Deletion, configuration and group retirement leave the journal unchanged. The invariant tracks replay at every live name, including rows outside a retired group.

The [method-specific requirements](../refinement/README.md) still apply to successful execution. A receipt consumer has five separate obligations.

* **Commitment** — select frames whose changes survived enclosing calls and transaction settlement.
* **Availability** — obtain every relevant log for the member, including deployment. The proofs cannot certify that an RPC query returned them all.
* **Ordering** — preserve block, transaction and log order, including each event’s position within a call.
* **Finality** — select the intended chain and handle reorganization according to its finality rules.
* **Hash assumptions** — replay equality follows by computation. Identifying a unique opening requires excluding the [journal model’s collision cases](../../Flat/External/Stamp.lean). Model-level deletion of a blank key uses the [separate blank-key premise](../edit/README.md#deletion-logs).

## Reproducing the check

Run `python3 formal/flat-owner/check-proxy.py --implementation` with the [proof dependencies](../README.md#run-locally). The checker compares the fresh Forge creation object against the manifest's `member.initCodePrefix` (creation code and the ABI-encoded implementation address) and requires that it does not contain the implementation runtime. It compares all 2,945 bytes of the example, including both ABI words, with the creation image exported from Lean.

The constructor reads a profile's code with EXTCODECOPY (`Profiles._plain`). The pinned Blanc has no lifted transfer for EXTCODECOPY, so the generator needs the Blanc patch the implementation certificate needs too.

The pinned Blanc generator loses the constant destination of a jump after a left shift followed by a right shift. [generate.py](generate.py) adds constant folding for SHL and SHR in a separate namespace for the constructor. Lean checks the two additional soundness cases, all entry points (32 for the current creation code) and suffix extension. The runtime checker and the dependency checkout stay unchanged. The generator can propose a tree but cannot establish a theorem by itself.

## Settlement in both directions

[creation_iff](InstallSettlement.lean) relates successful installation with a requested gas reserve to a successful raw execution with that reserve plus 9,000 gas. The deposit is exactly 200 gas per byte of the 45-byte proxy. [raw_clean](InstallClean.lean) derives the absence of an error from the supported instructions on a successful constructor path. [Member.build_install](../construction/README.md) constructs this execution from the input checks with 595,000 gas at frame entry, including deposit.

## Limits

The proof starts with a creation message containing the selected code. It does not derive that message from a factory, predict a CREATE2 address or cover gas costs outside the creation frame. This constructor checks external code and can reject a profile or the implementation. The example deployment exercises success locally. Code identity at future calls, verifier interpretation, receipt availability and device behavior remain separate obligations.
