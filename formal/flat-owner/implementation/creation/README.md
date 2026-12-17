# Creation of a FlatMember

[Member.deployed](InitResult.lean) starts at Jaune's `processCreateMessage`. If a zero-value creation with the specified image succeeds on a covered fork, the member's code is the 45-byte proxy followed by its 32-byte genesis key, and its [postcondition](InitMember.lean) fixes the complete storage, both code hashes the constructor checks and the complete event list.

The constructor is `constructor(address implementation, bytes32 material)`. It requires `implementation.codehash == FLAT_SAFE_OWNER_RUNTIME`, calls `_announce(Profiles.leanSphincsF(), material)`, stores only the creation time and returns `proxy(implementation) ++ material` (77 bytes). The genesis plan, group 0's head, row 0 and its history root are not written: the implementation computes them from the key in the member's code (`_genesis`, `rowAt`, `historyRoot`) until row 0 is first written.

The arguments are the pinned implementation address and a key. The theorem covers every key. It derives a nonzero key, the implementation's code hash, the code hash of the pinned leanSPHINCS-f verifier (the built-in genesis profile's dependency), a nonzero registration stamp and empty storage at the start of creation.

## Results

| Result | Statement |
| --- | --- |
| [path](InitPath.lean), [constructor_run](InitMember.lean), [constructor_frame](InitMember.lean) | From PC zero of the creation image: `Constructed` (both code hashes, nonzero key and stamp, the storage function, the logs, the returned code) and `Written`. |
| [written](InitStorage.lean) | Exactly one storage word: slot 0 is `(block.timestamp mod 2^64) * 2^64` (era 0, `_created`, row 0 not written), every other slot is zero. |
| [announce](InitAnnounce.lean), [Installed.logs](InitMember.lean) | Exactly four events at the member's address, listed below. |
| [proxy_return](InitReturn.lean), [install](InitMember.lean) | The returned and deposited code is `FlatProxy.runtime key` (77 bytes). |
| [check](InitCheck.lean), [checked](InitResult.lean), [refuses](InitResult.lean), [refuses_message](InitResult.lean) | Every successful run saw `FLAT_SAFE_OWNER_RUNTIME` as the implementation's code hash; with any other code hash (including an empty account) the constructor has no successful run and the creation message installs no member. |
| [present](InitProfile.lean) | The built-in profile's presence check passed: the leanSPHINCS-f verifier at 0x0652…2adf has code hash 0x60a9…8579. |
| [first_fields](InitStorage.lean), [genesis_state](InitStorage.lean), [Installed.genesis](InitMember.lean) | Through the layout, slot 0 holds the fields of `Flat.Genesis.creation now`. For the member `member s pk` (the contract's hash functions, the genesis profile and the key in the member's code), the model's computed genesis at creation is what the previous constructor stored (`Flat.Genesis.genesis`), and its plan hash, head and stamp are the words the creation code hashed and emitted (`member_plan`, `member_head`, `member_stamp`). |
| [code_material](InitStorage.lean) | `Flat.Genesis.material` of the returned code is the key. |
| [bootstrap_reads](InitStorage.lean), [bootstrap](InitStorage.lean), [Installed.bootstrap](InitMember.lean) | Every query whose words are apart from slot 0 (`Away`) reads the initial book `Agile.initial (firstPlan genesisId key)` (Layout's `Rep`). |
| [Installed.initial](InitInvariant.lean), [codec_head](InitInvariant.lean) | The refinement invariant `All.Invariant` holds at the new member: under creation's codec, whose group heads are edit's history codec `Edit.historyHead` (`rfl`), its storage represents the initial book for every query apart from slot 0, the history is the empty deadline-model run and every live key height is at most 64. `All.advance` carries it across successful calls. |
| [genesisMaterial_runtime](InitGenesisOf.lean), [Installed.key](InitGenesisOf.lean), [genesisStamp_eq](InitGenesisOf.lean), [Installed.genesisOf](InitGenesisOf.lean) | The runtime's key reader (`_genesisMaterial()`: EXTCODESIZE, then EXTCODECOPY of bytes 45 to 76 of the member's own code, read most significant byte first) returns `key.toNat` on `FlatProxy.runtime key`. At a later call whose frame has the creation frame's domain (`domain s = domain (frame msg)`: same member address and chain) and whose state still holds the deposited code at the member's address, `GenesisOf s b (codec (frame msg) pk head)` holds for every head codec: the code carries the key, the runtime's row-0 stamp `genesisStampOf` is the constructor's `stampWord`, the codec names the genesis plan hash, and the key is nonzero. This discharges the `genesis` premise of the runtime contexts (approval, retire, configure, edit, reset) for a created member. |
| [Installed.genesisHashes](InitGenesisOf.lean) | Under the same two premises, `GenesisHashes s b`: the bootstrap fact is a nonzero constant (`fact_nonzero`, the kernel computation of `fact_ne` in [construction/BuildHash.lean](../construction/BuildHash.lean), which cannot be imported next to `GenesisHashes` because construction/ and progress/ both define `Forward.Reaches.jump`) and row 0's stamp is the stamp the creation checked (`Installed.root`). Only the genesis row's dated root (`HistoryHashes.date`) stays a per-member premise: it includes the creation time and the constructor never computes it. |
| [deposit](InitDeposit.lean), [settlement](InitSettlement.lean), [installs](InstallSettlement.lean), [creation_iff](InstallSettlement.lean), [raw_clean](InstallClean.lean) | Deposit costs 77 × 200 = 15,400 gas and keeps the constructor's storage and logs; budget transfer in both directions; no error on a successful constructor path. |

The premise `0 < block.timestamp mod 2^64` (`started`) is needed only for the genesis and the initial book: the contract stores `uint64(block.timestamp)`, and a zero creation time means "no genesis" (`Flat.Genesis.no_genesis`).

## How the proof works

1. [Settlement](InitSettlement.lean) recovers the raw execution from a successful creation and proves that a returned member code could pay its code-deposit charge.
2. [The constructor lift](Local/Lift.lean) checks the whole 2,881-byte creation code (2,849 bytes of code and the 32-byte LEAN_SPHINCS_F ID it copies with CODECOPY) and permits an arbitrary [suffix](Local/Suffix.lean). [The image](Local/Interop.lean) appends the constructor arguments, the implementation address and the genesis key. [constant](InitArgs.lean) reads the ID back from the image.
3. [Dispatch](InitFront.lean) and [argument decoding](InitDecode.lean) reach the constructor body with the key and the implementation address. [check](InitCheck.lean) walks the EXTCODEHASH comparison and builds the leanSPHINCS-f descriptor in memory.
4. [_announce](InitAnnounce.lean): the profile ID and built-in code ([profileId, builtinLsf](InitProfile.lean)), the one-time flag, the presence check ([present](InitProfile.lean)), the nonzero key, `_keep` (no write for a built-in, [keep](InitProfile.lean)), the slot-0 write, `_genesis` ([genesis](InitGenesis.lean): plan hash, write digest, domain, context, fact and bind, from [InitHash](InitHash.lean)) and the four events, with the root key encoded by [keyEncode](InitGenesis.lean).
5. [The return path](InitReturn.lean) proves the exact 77 bytes. [Deposit](InitDeposit.lean) installs them for 15,400 gas and preserves the constructor's storage and logs.

## Bootstrap events

[Installed.logs](InitMember.lean) gives the complete event list of the successful creation frame after code deposit (`announceLogs`). The emitter is the new member address.

| Event in order | Topics after the signature | Data |
| --- | --- | --- |
| `Reset` | Era 1, the genesis plan hash | Empty |
| `Configured` | LEAN_SPHINCS_F | ABI true |
| `Installed` | Row 0's genesis stamp, zero predecessor | 128 bytes: the context, `fact(Bootstrap, LEAN_SPHINCS_F)`, zero acceptance and `block.timestamp` |
| `Written` | Row zero, the stamp | Six 32-byte words: LEAN_SPHINCS_F, the key, three zeros and rights 3 |

The plan hash and the stamp are `member_plan` and `member_stamp` of the model member, so the events carry the computed genesis.

## Changes from the previous constructor proof

The previous constructor took a profile (six words) and stored the descriptor, the plan hash, group 0's head, row 0, the admission, era 1 and the dated root (17 slots). The new one takes only the key, uses the built-in leanSPHINCS-f profile and stores one word. Results changed as follows.

Renamed or restated:

* `path`, `constructor_run`, `constructor_frame`, `install`, `deployed`, `installs`, `creation_iff`, `raw_clean`, `deposit`, `settlement`, `empty_storage`, `proxy_return`, `dispatch`, `decode`, `args_len`, `creation_size`, `window`, `abi`: same roles. No profile or `Bounds` argument; no `Distinct` premise (one written slot needs no separation among written slots); the output is `FlatProxy.runtime key`; the deposit is 15,400 gas (was 9,000 for 45 bytes). `raw_clean` adds TIMESTAMP and EXTCODECOPY to the supported instructions and drops NUMBER.
* `Installed` (InitMember): `checked`, `registered` and `reusable` are replaced by `implementation` and `verifier` (the two code hashes the constructor reads); `dated` is dropped (no history root is stored; the computed root is in `Installed.genesis`). Its nonzero fact moved to the per-call premises of edit, reset and migration (`history`, and `HistoryHashes.date` for the getter), because the genesis row's dated root includes the creation time; `stored` is `Written` (one word); `initial` (the refinement's `All.Invariant`) is no longer a field: `Installed.bootstrap` gives its `Rep` part for any head codec with blank empty groups, and the theorem `Installed.initial` (InitInvariant) gives the whole invariant for the head codec `Edit.historyHead`, with premises `started`, `away` and `named` instead of the old `reads` parameter of `Installed`. The invariant's history is now a run of the deadline model (`Deadline.Run`).
* `FlatSafeOwner.Init.bootstrap_reads` and `FlatSafeOwner.Init.bootstrap` become `Init.Member.bootstrap_reads` and `Init.Member.bootstrap`, for Layout's new `BootstrapReads` (slot 0, empty head and row words, no admission word). The separation premise `Frame` becomes `Away`: only "not slot 0" is needed. The codec takes the group-head commitment as a parameter (the runtime proofs' `Edit.historyHead`) with `blank : head g ⟨0, []⟩ = 0`.

Dropped:

* `profile`, `writeProfile`, `FlatSafeOwner.Init.registered`, `FlatSafeOwner.Init.interprets`: no profile argument and no stored descriptor; the built-in profile is read from code.
* `start`, `beginPlan`, `advanceFields`, `register`, `firstHead`, `eventRoom`, `installFields`, `complete`, `firstManager`, `firstBook`, `bootstrapFact`: the storage writes of `_begin`/`_install` are gone. Their hashing is now in `genesisPlan`, `writeEncode`, `genesis`, `fact` and `bind`; the events in `announce`.

Added: `constant`, `check`, `profileId`, `builtinLsf`, `present`, `keep`, `nonzero`, `plain`, `domain`, `fact`, `bind`, `genesisPlan`, `writeEncode`, `keyEncode`, `genesis`, `announce`, `written`, `first_fields`, `member_plan`, `member_head`, `member_stamp`, `code_material`, `genesis_state`, `Installed.genesis`, `Installed.bootstrap`, `codec_head`, `checked`, `refuses`, `refuses_message`, `runtime_head`, and for later calls on the member (review finding F8) `genesisMaterial_runtime`, `key_word`, `fact_nonzero`, `domain_parts`, `genesisStamp_eq`, `Installed.key`, `Installed.genesisOf`, `Installed.genesisHashes`.

## Replay across member calls

[InitOpening](InitOpening.lean), [InitJournal](InitJournal.lean), [InitJournalStep](InitJournalStep.lean) and [InitJournalMember](InitJournalMember.lean) are ported (history helper). Results keep their names: `Init.Member.genesis_replay`, `Init.Member.Installed.replay_logs`, `Init.Member.Installed.journal`, `Journal.initial`, `Journal.Invariant.frame`, `Journal.retire_linked`, `Journal.advance`, `Journal.member_advance`. Changed statements, and why:

- The genesis link is `External.genesis (domain s) (firstPlan genesisId (keyOf pk))` (no profile argument). The `plan` and `head` premises are `plans 1 = planWord 1 0 lsfId pk` and the head digest `headWord pk`; the replayed stamp is `stampWord s pk` (`member_plan`, `member_head`, `member_stamp`). `Installed.journal` takes the group-head commitment as a parameter of the codec.
- `Journal.initial` starts from `Installed msg post pk` with the premises of `Installed.initial` (`started`, `Away`, the genesis name) at the codec `codec (frame msg) pk Edit.historyHead`.
- The model steps are deadline steps (`Deadline.step`); the journal's history records the model step each lands on (`Deadline.lands`), and the links are `External.emitted … (Deadline.plain a)`. `retire_linked` takes a deadline step.
- `Journal.advance` takes `data : s.data.length < 2^256` (the bridges need it) and the new `All.Conditions`; the configure batch's event carries the switch word (`Config.configuredLog s (targetId s) (cdw s 228)`). Edit and reset use edit's and reset's opening results (`Edit.edit_replay_logs`, `Edit.edit_journal`, `Reset.reset_replay_logs`, `Reset.reset_journal`) with the bridges' contexts (edit at a checked state `o`, reset at the acceptance's state).
- `Journal.member_advance`: the member's code is `FlatProxy.runtime key` (the proxy followed by its first key).

## Reproducing the check

Run `python3 formal/flat-owner/check-proxy.py --implementation` with the [proof dependencies](../README.md#run-locally), or in developer mode `check-proxy.py --work DIR --only creation`. The checker compares the fresh Forge creation object against the manifest's `member.initCodePrefix` (creation code and the ABI-encoded implementation address) and requires that it does not contain the implementation runtime. It compares all 2,945 bytes of the example, including both ABI words, with the creation image exported from Lean.

The constructor reads a profile's code with EXTCODECOPY (`Profiles._plain`). The pinned Blanc has no lifted transfer for EXTCODECOPY, so the generator needs the Blanc patch the implementation certificate needs too.

The pinned Blanc generator loses the constant destination of a jump after a left shift followed by a right shift. [generate.py](generate.py) adds constant folding for SHL and SHR in a separate namespace for the constructor. Lean checks the two additional soundness cases, all entry points (32 for the current creation code) and suffix extension. The runtime checker and the dependency checkout stay unchanged. The generator can propose a tree but cannot establish a theorem by itself.

## Limits

The proof starts with a creation message containing the selected code. It does not derive that message from a factory, predict a CREATE2 address or cover gas costs outside the creation frame. The constructor checks external code and can reject the implementation; the example deployment exercises success locally. Code identity at future calls (the `code` premise of `Installed.genesisOf`), verifier interpretation, receipt availability and device behavior remain separate obligations. Interpreting the genesis link as unique needs the journal model's collision assumptions.
