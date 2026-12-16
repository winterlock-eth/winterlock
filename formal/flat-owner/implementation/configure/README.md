# Profile admission and retirement

[The entry theorem](ConfigProof.lean) starts at PC 0 of the pinned implementation on a covered fork with a fresh frame, the compiled `configure` selector and a successful execution. It proves who authorized the change, which profile changed, the exact storage writes and the final manager check. It requires no assumption that the proposed profile is already registered.

| Requested action | What must hold before the change | What happens |
|---|---|---|
| Enable | Block time at most the signed deadline, ID unretired, not admitted in the current era, the submitted profile present (`_present(id, p)`) | Write the six profile fields unless the ID is built in, then the current era into the status word |
| Retire | Block time at most the signed deadline, ID unretired | Set the status word's retirement byte to 1, even for an ID never admitted |

## Authorization

[Dispatch](ConfigFront.lean) decodes both 128-bit row IDs, the enable flag and the `Signed{deadline, proof}` struct (deadline and proof slice, [ConfigArgs](ConfigArgs.lean)). [Copy](ConfigCopy.lean) checks both addresses and the one-time flag. [The profile ID](ConfigHash.lean) hashes the format tag, adapter, runtime hash, dependency address and runtime hash, parameters and one-time flag in ABI order.

[The body up to `_verify`](ConfigAuthorize.lean) runs the signer's manager check, `_current(deadline)`, the ID, the status word's retirement byte ([gate](ConfigGate.lean)) and [the digest](ConfigDigest.lean): `_statement(Op.Configure, signer, keccak(id ‖ enable ‖ deadline))`, which binds the owner domain, operation 0, signer and current stamp to the profile ID, the enable flag and the deadline. The survivor is an unsigned hint.

`_verify` is the retire folder's [`verifyAtRun`](../retire/RetireVerify.lean) on the configure proof slice: a built-in profile's verifier is called in place, any other profile's adapter after the presence check. [`verifier_payload`](ConfigModel.lean) reads what it accepted in model terms (the issuer's key material, the model's configure digest, index and height zero, the decoded proof). [With the exact leanSphincs-f runtimes](ConfigLsf.lean) the proof is 4,660 bytes and verifies under the reference algorithm, or the code at the pinned address collides with the verified runtime under Keccak-256. This check is on the manager's profile. Retiring a different profile does not require the retired code to be available.

## Storage and surviving manager

[The enable checks](ConfigEnableGuard.lean) read `_admitted(id)` and `_present(id, p)` at the actual observation point. [`_keep`](ConfigWrite.lean) writes nothing for a built-in ID and otherwise the six words, preserving the high 96 bits above both addresses and the high 248 bits above the one-time flag. [The status write](ConfigEnableWrite.lean) reads the era after those stores and preserves everything above the 64-bit admission field, including the retirement byte. The raw write theorems describe these sequences even if mapping slots coincide.

[The read-back](ConfigStored.lean) requires slot 0 (the era) to miss the status word and the profile words, and the status word to miss the profile words. Under those local exclusions, `_profile(id)` returns the submission (a built-in ID: its built-in profile, which hashes to the same ID), the status word holds the original era and the retirement byte is kept.

[Retirement](ConfigRetire.lean) changes only byte 8 (bits 64 to 71) of the status word. [The final manager check](ConfigFinish.lean) runs after either branch. It requires MANAGE on a live row, a current admission, no retirement and matching code. Therefore **the manager that survives retirement cannot use the just-retired ID**. This follows without storage separation or a hash assumption. Control of a corresponding secret key remains outside the check.

## Model step

[The bridge](ConfigBridge.lean) constructs the deadline model's `configure` action from the call: the Agile order, the signed deadline and the decoded proof. It proves `Deadline.step` at the block's time, preserves the ledger and the storage representation for the requested observations, and derives the final manager in the updated catalog. [The proxy version](ConfigMember.lean) uses the member's address and storage under the [delegation premises](../../proxy/README.md).

The bridge returns the two manager inspections and the state at which the submitted profile was observed, and assumes for them (as `retire_bridge` does) a represented reachable prior state, the genesis and slot codec laws, coverage of the signer, target and survivor lookups, and the profile environments. [The frame](ConfigFrame.lean) excludes overlaps with the fields read in each observation. Retirement needs exclusions only for its single write. If a queried scheme names the target ID it must be the target scheme. The model distinguishes reusable and one-time schemes while the contract indexes profiles by a single hash.

One premise is a hash assumption: `BuiltinNamed` (in the frame) says that a submitted profile whose ID is a built-in ID is that built-in profile. The contract never stores a built-in profile, so the model reads the built-in descriptor for it. [`builtin_collision`](ConfigFrame.lean) shows that a call violating `BuiltinNamed` exhibits a Keccak-256 collision on full inputs: the submitted profile's and the built-in profile's 224-byte `Profiles.id` encodings differ and hash to the same ID.

The [environment premises](ConfigBridge.lean) interpret the two observed manager profiles and the issuer's cryptographic verifier ([`VerifierSound`](ConfigGrant.lean), on the signed deadline). Only enabling needs an [interpretation of the proposed profile](ConfigSwitch.lean). The model step concerns successful calls. Availability of either manager key and future code identity remain separate obligations.

## Configuration logs

[`configure_logged`](ConfigProof.lean) proves that either successful branch appends exactly one [`Configured`](ConfigFinish.lean) after the manager check. The two topics are the compiled signature hash and the ID of the submitted profile. The 32-byte data word is the enable flag: one for admission and zero for retirement. No registration link is emitted.

[`member_logs`](ConfigMember.lean) carries this result through delegation at the member address without the model or slot-separation premises. [`member_bridge`](ConfigMember.lean) supplies the same log alongside the catalog step. The [commitment, log availability, ordering and finality conditions](../edit/README.md#member-logs) for receipt consumers still apply.

## Changes for the D17 runtime (05870c16)

What changed in the statements, and why:

- **Signed deadline.** `Authorized` (was the old begin/approve facts) adds `current : time ≤ configDeadline s` and `deadline : configDeadline s < 2^64`; the digest ([`digest`](ConfigDigest.lean), [`digest_law`](ConfigModel.lean)) ends with the deadline; the model action is `Deadline.Action.configure order ⟨deadline, proof⟩` and [`step`](ConfigStep.lean), [`configure_bridge`](ConfigBridge.lean) and [`member_bridge`](ConfigMember.lean) prove `Deadline.step` at `s.benvStat.time` (was `Agile.step`). `VerifierSound` (was `Edit.SoundFor` on the old digest) speaks of `Env.signed` with the deadline.
- **Status word.** One word `{uint64 admitted; bool retired}` replaces the admission and retirement mappings (slots 5 and 6). [`retirement`](ConfigProof.lean) now states the retirement byte (`/ 2^64 % 256 = 1`), that the admission field is kept, and that every other word is kept; the survivor result is stated on `rowView` (the row `_manager` read) instead of the old `lookup`. [`admission`](ConfigProof.lean) states `Enabled` on the status word and `profileHash (profileWord …) = targetId`.
- **Built-in profiles are not stored.** `_keep` skips built-in IDs, so `Enabled.profile` (in [ConfigStored](ConfigStored.lean)) reads back the built-in profile for a built-in ID. The model bridge needs the target's kind after enabling a built-in ID; the frame adds `BuiltinNamed s` (the submitted profile of a built-in ID is the built-in profile). This premise is new and is a hash assumption: [`builtin_collision`](ConfigFrame.lean) proves that a call violating it exhibits two different 224-byte encodings (`profileBytes`: the format tag and the six profile words, as `Profiles.id` hashes them) with the same Keccak-256 hash. An earlier version of `builtin_collision` concluded only `∃ p q, p ≠ q ∧ profileHash p = profileHash q`, which holds with no hypothesis (`be 32` drops the bits above 2^256 of the unbounded `Nat` fields); the restated result bounds both encodings' words below 2^256 and concludes the byte-level collision.
- **Presence.** `_present(id, p)` replaces the old profile-match check: `Admission.present` names the observed state (same storage, every nonempty code kept) and `PresentFor`; `TargetEnvironment` is the retire folder's `ProfileEnvironmentAt` for the submitted profile at that state (was a quantifier over all states with the same storage).
- **Manager checks.** `managers` states `Manager` for the issuer before and the survivor after (was edit's `CheckedManager`, which this port does not use). The bridge's manager facts use the retire folder's `Inspection`, `read_law` and `manager_facts` (was `InspectionContext`).
- **Removed.** `approved` (ConfigAnswer: the old adapter answer) is replaced by `verifier_payload`; `beginConfig` (ConfigBegin) by `authorize`; `manager` (ConfigManager) is inside `configure_bridge`; ConfigProfile's `proposed` moved to ConfigArgs and `ProfileAt` is the retire folder's. **New results:** `finish`, `stored`, `digest_law`, `invocation_key`, `verifier_payload`, `builtin_collision`.
- **Log.** `configuredLog s id enable` names the data word (the enable flag) explicitly.
- **Restored: soundness is required only for reusable actor keys, as before the port.** `Context.sound` is `∀ k g, row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false → VerifierSound …` (the old `Checks.sound` premise), and [`step`](ConfigStep.lean) takes `sound : kind = false → VerifierSound …`; the step derives `kind = false` from the issuer's manager check before it uses `sound`.
