# A counted D6 transaction

[Sign.counted_d6](D6Counted.lean) connects a successful call to either signature method to one live credential, a counted Safe transaction and a WOTS reference root. It derives the magic return word, storage preservation, the nonce observation, and the same approval digest in the model and the executing owner.

The verifier uses leaf `2 * (nonce - start) + kind`. The two transaction kinds select separate leaves. The accepted nonce lies in the stored window. A message cannot satisfy these conditions. The theorem takes the upper bound of 64 on the voter's model key height as a premise; the [live-row invariant](../refinement/AllHeight.lean) `All.Bounded` implies it. The D6 check (in place or in the adapter) supplies the positive lower bound.

The [forward proof](../adapters/README.md#wots-d6) constructs a successful transaction vote from reference acceptance on the selected leaf.

## The owner's in-place check (05870c16)

D6 is a built-in profile (code 3): the owner makes the adapter's tests itself and calls the pinned `WotsVerifierD6` directly (`Profiles.checkBuiltin`), so a vote on a built-in D6 row never calls the D6 adapter. [D6Builtin](D6Builtin.lean) proves `d6_leaf`: when that check passed (invoke's memory-free `D6Accepts`) and the dependency holds the exact `WotsVerifierD6` runtime at an ordinary address, the proof slice satisfies `D6Leaf`: height 1 to 64, index below `2^height`, `1240 + 24 * height` bytes, root and seed in the first 64 bytes (root nonzero with zero low 64 bits, seed below `2^128`), the stored key equal to `d6Key root seed` (the adapter's `keyOf`), and the reference computation `Wots.sharedComputeRoot` returning the root for the remaining proof at that leaf. The height bound comes from the check itself. The adapter proofs below describe the D6 adapter contract, which a configured profile may name. [SignD6](SignD6.lean) joins both: `D6Pinned` is the built-in verifier at its fixed address, or a configured profile's adapter and dependency (`D6Pins`), and `d6_accepts` turns the owner's acceptance into `D6Valid` either way (the built-in profile's parameter word is zero).

## How the bytes are checked

1. [Dispatch](D6Dispatch.lean) and [input decoding](D6Input.lean) start with a fresh adapter execution that returned the true word. [Bounds](D6Bounds.lean) derives a zero parameter word, a height from 1 to 64, an index below `2^height` and a proof length of `1240 + 24 * height` bytes.
2. The first 64 bytes encode the root and public seed. [The root check](D6Root.lean) requires a nonzero root with zero low 64 bits. [The commitment](D6Commit.lean) and [equality check](D6Bind.lean) bind the stored material to Keccak of the compiled domain word, root and 128-bit seed, each encoded in 32 bytes.
3. [Encoding](D6Encode.lean) and [forwarding](D6Forward.lean) follow the nested static call. The dependency receives parameter word `0x1af00000418`, seed, index, digest and the remaining proof. ABI padding lies outside the proof. [The verifier](D6Verifier.lean) returns exactly one word equal to [the reference computation](../../../wots/Wots/Spec.lean). A bad digit sum produces zero, which cannot match the accepted root.
4. [The complete adapter proof](D6Adapter.lean) combines the two pinned executions. [The owner proof](SignD6.lean) derives the transaction lane, nonce and index. These statements do not need a model verifier. [Sign.sound_d6](D6Model.lean) supplies the verifier implication for the generic approval bridge when the model uses that reference computation.

## Assumptions and limits

The bytecode implication needs the exact WotsVerifierD6 image (and, for a configured profile, the D6Profile image) at ordinary addresses on the entry state; nonempty code survives the nonce and `VERSION()` calls before the vote (`CodeKept`). A hash comparison alone does not supply these premises. The [deployment check](../../check-proxy.py) compares both local deployments to their proof inputs. The counted approval additionally needs the selected row and profile represented in storage, the member's genesis key (`GenesisOf`), the slot and chain codecs, the voter's height bound and the profile interpretation in [TreeProfile](D6Counted.lean).

A verifier can check the selected leaf but cannot see a second signature that was never submitted. This proof assumes no single-use guarantee and establishes none. The [device argument](../../SAFE.md) covers the separate signing and recovery assumptions.
