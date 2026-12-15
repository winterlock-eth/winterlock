# Profile admission and retirement

[The entry theorem](ConfigProof.lean) starts at PC 0 of the pinned implementation on a covered fork with a fresh frame, the compiled `configure` selector and a successful execution. It proves who authorized the change, which profile changed, the exact storage writes and the final manager check. It requires no assumption that the proposed profile is already registered.

| Requested action | What must hold before the change | What happens |
|---|---|---|
| Enable | ID unretired, admission different from current era, proposed profile passes the code checks | Write all six profile fields and the current era |
| Retire | ID unretired | Set the retirement byte to 1, even for an ID never admitted |

## Authorization

[Dispatch](ConfigFront.lean) decodes both 128-bit row IDs, the enable flag and the dynamic proof slice. [Copy](ConfigCopy.lean) checks both addresses and the one-time flag. [The profile ID](ConfigHash.lean) hashes the format tag, adapter, runtime hash, dependency address and runtime hash, parameters and one-time flag in ABI order.

[The signer](ConfigBegin.lean) must pass the manager check on entry. [The grant](ConfigAuthorize.lean) comes from that row’s current key. [The digest](ConfigDigest.lean) binds the owner domain, operation 0, signer and current stamp to the profile ID and enable flag. The survivor is an unsigned hint.

[The adapter](ConfigAnswer.lean) receives the exact manager material, digest, index zero, height and proof. The registered code checks pass and the call returns the true word. [With the exact leanSphincs-f runtimes](ConfigLsf.lean), ordinary dispatch and a zero-height issuer, the proof is 4,660 bytes and verifies under the reference algorithm. This check is on the manager’s profile. Retiring a different profile does not require the retired code to be available.

## Storage and surviving manager

[Admission](ConfigEnableGuard.lean) checks the proposed profile at the actual observation point. [The six writes](ConfigWrite.lean) preserve the high 96 bits above both addresses and the high 248 bits above the one-time flag. [The admission write](ConfigEnableWrite.lean) reads the era after those stores and preserves the high 192 bits of the admission word. The raw write theorem describes this sequence even if mapping slots coincide.

[The live lookup](ConfigStored.lean) requires the profile and admission writes to miss the era and retirement slots, and the admission slot to miss the profile. Under those local exclusions, the stored descriptor equals the submission, hashes to the computed ID and is admitted in the original era.

[Retirement](ConfigRetire.lean) changes only the low byte of the retirement slot. [The final manager check](ConfigFinish.lean) runs after either branch. It requires MANAGE on a live row, a current admission, no retirement and matching code. Therefore **the manager that survives retirement cannot use the just-retired ID**. This follows without storage separation or a hash assumption. Control of a corresponding secret key remains outside the check.

## Model step

[The bridge](ConfigBridge.lean) constructs the Agile configuration order and proof from the call. It proves the exact step, preserves the ledger and the storage representation for the requested observations, and derives the final manager in the updated catalog. [The proxy version](ConfigMember.lean) uses the member’s address and storage under the [delegation premises](../../proxy/README.md).

The bridge assumes a represented reachable prior state, coverage of the signer, target and survivor lookups, and the slot codec. [The frame](ConfigFrame.lean) excludes overlaps with the fields read in each observation. Retirement needs exclusions only for its single write. If a queried scheme names the target ID it must have the same kind as the submitted descriptor. The model distinguishes reusable and one-time schemes while the contract indexes profiles by a single hash.

The [environment premises](ConfigStep.lean) interpret the two observed manager profiles and the issuer’s cryptographic verifier. Only enabling needs an [interpretation of the proposed profile](ConfigSwitch.lean). The model step concerns successful calls. Availability of either manager key and future code identity remain separate obligations.

## Configuration logs

[`configure_logged`](ConfigProof.lean) proves that either successful branch appends exactly one [`Configured`](ConfigFinish.lean) after the manager check. The two topics are the compiled signature hash and the ID of the submitted profile. The 32-byte data word encodes true for admission and false for retirement. No registration link is emitted.

[`member_logs`](ConfigMember.lean) carries this result through delegation at the member address without the model or slot-separation premises. [`member_bridge`](ConfigMember.lean) supplies the same log alongside the catalog step. The [commitment, log availability, ordering and finality conditions](../edit/README.md#member-logs) for receipt consumers still apply.
