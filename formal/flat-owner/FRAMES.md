# Can the owner adopt HASCLAIM after deployment?

**Yes for an existing Safe owner seat.** The immutable owner can admit a new verification profile on each supporting chain. No opcode, reserved verifier address, checker or protocol version needs to be embedded in the permanent owner today. This is separate from making Winterlock the sender of a frame transaction. The current Safe integration has no native VERIFY, APPROVE, payment or frame execution entry point.

The analysis follows the [EIP-8141 draft](https://eips.ethereum.org/EIPS/eip-8141). Recheck the activated rules on each network before admitting a profile. The earlier ProtocolKeyOwner experiment in the [decision log](../../docs/decisions.md) used different draft parameters.

## Existing Safe seat

1. A manager admits a reviewed adapter with a pinned runtime. Bind the exact claim verifier in that runtime or in fixed profile parameters. A contract proof verifier can be the pinned dependency. A reserved protocol verifier is a claim-only address and may have no code. Do not pass it as the ordinary dependency to [Profiles.present](../../contracts/src/flat/Profiles.sol). Reserve that field for actual code, for example an ordinary fallback verifier.
2. Install a new credential or self-rotate an eligible reusable row into the new profile with the original authorization and new proof of possession. An algorithm-compatible adapter can reuse the same public key. The row stamp changes. Pending approvals under the old stamp expire. Accounts with allowlists must admit the new profile and any required historical facts before switching. Keep a working management route independent of frame availability.
3. Sign the new row's exact Winterlock approval digest. A [proof frame](https://eips.ethereum.org/EIPS/eip-8141#proof-frames) carries the nonzero key, that explicit nonzero message and the proof. A zero message in the frame selects the outer transaction hash. The bare Safe hash and the outer transaction hash are both wrong for this approval.
4. An independently authorized frame sender calls Safe.execTransaction after validation. The owner checks the Safe preimage, incremented Safe nonce, row, scope, rights and current profile. During this ordinary execution the adapter queries [HASCLAIM](https://eips.ethereum.org/EIPS/eip-8141#hasclaim-instruction) with the trusted verifier, exact key and Winterlock digest. The Safe guard can check its usual registration path. Neither the approval nor the claim supplies the outer sender's authorization.
5. For ordinary execution and off-chain messages keep a direct signature route. Use disjoint encodings so that a missing claim never silently selects a fallback. The account sees the profile ID. If it must distinguish a mandatory claim from an ordinary signature, use separate profile IDs or a dedicated profile requiring a claim for every transaction and ordinary signatures for possession and administration.

The verifier interface gives the adapter a digest without a purpose tag. The [test adapter](../../contracts/test/flat/FrameFixture.sol) therefore reconstructs the typed transaction approval from a 192-byte opening containing the plan hash, row, stamp, Safe address, Safe digest and nonce. It checks the domain using the calling member address. The claim branch is unavailable for management, possession and messages under the digest binding assumption. This preserves the separation of administration and payment without adding a permanent owner hook.

## Which keys work?

* **Existing leanSPHINCS-f.** The raw [contract verifier](../../contracts/src/LeanSphincsFVerifier.sol) receives key, digest and proof, and reverts on failure. That is the appropriate contract-proof convention. A successful call returning false would still prove a claim under this draft. The current adapter itself calls another contract and cannot run in the proof frame's pure context.
* **Native leanSPHINCS.** The [draft protocol verifier](https://eips.ethereum.org/EIPS/eip-8141#protocol-verifiers) uses the Keccak-256 hash of a 36-byte public key, with the key followed by a 5,646-byte signature in the proof. Winterlock's current leanSPHINCS-f uses a 32-byte key and a 4,660-byte signature. Native verification requires a compatible key and a new profile. Its public key hash fits the existing material word.
* **WOTS D6.** The current verifier computes a root. A claim requires a pure verifier that checks equality and rejects on mismatch. The same 32-byte claim key must bind the intended root, seed, height and leaf index, for example by hashing the registered material commitment with height and index. The account adapter recomputes this value from the live key and the index derived from the Safe nonce. The proof verifier must open and check that commitment. Merely putting an index into an unverified proof is insufficient. Neither the frame nonce nor a claim resolves device rollback or one-time signing history.

## Costs and limits

The [public mempool rules](https://eips.ethereum.org/EIPS/eip-8141#mempool) cap validation execution limits at 100,000 gas including proof frames. The [current verifier proof](../lsf-evm/README.md) gives 96,703 gas under its covered schedules. Adding a cold entry of 2,600 gives 99,303. With a 3,000 cold charge under [EIP-8038](https://eips.ethereum.org/EIPS/eip-8038), the estimate is 99,703 if internal costs are unchanged. This leaves very little for outer validation. A lower-cost pure verifier or the native scheme is a more practical target. These are estimates, not measurements on a frame-enabled client.

During public validation, reading a separate owner's storage would also conflict with the draft's sender-only storage rule. Using Safe as an execution target after validation avoids relying on those reads during the validation prefix. A future requirement to authorize the outer frame as the native sender needs a separate design decision before freezing its address.

## Local evidence

[The migration test](../../contracts/test/flat/FlatSafe.t.sol) uses real leanSPHINCS-f signatures and real local Safes. It switches the same key's profile, rejects a stale signature, an absent claim and a proof over the wrong digest, accepts the exact approval and then executes another payment via ordinary verification. A transient tuple in a test contract stands in for the protocol lookup. This exercises the existing owner interface. The fixture does not implement the opcode, the pure context, the validation prefix, public mempool admission or a native frame sender.

~~~sh
(cd contracts && forge test --isolate --match-test 'test_frame_claim_migration_same_device_and_safe|test_exactGasOfTheProof' -vv)
~~~
