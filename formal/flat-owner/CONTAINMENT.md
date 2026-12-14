# What if one WOTS leaf is compromised?

**In the ordinary Safe transaction path, one isolated leaf can affect one owner's vote at one nonce on one Safe and chain. That one vote can still be decisive.** A payment made at that nonce stays paid. A decision about the Safe's owners or threshold may affect later transactions.

This experiment uses the current three-slot [Owner model](../owner/Owner/Model.lean). It requires no change to the owner, the key log or the Safe. It is separate from the [reservation experiment](SAFE.md).

## Three cases worth separating

| What happened | Consequence |
|---|---|
| The same digest was signed again with the same deterministic implementation | Repeating identical signature bytes discloses no additional chain values. |
| Two distinct digests were signed by one leaf | Treat that leaf as compromised. Other leaves, tree secrets and higher-level keys are assumed independent here. |
| A profile containing the signing secrets and an old log was restored or copied | Many leaves could be at risk. Retire the affected device slot on each chain and pair a fresh device once control is established. Review open approvals and already executed transactions. |

A normal payment and replacement use distinct leaves. A key index is local to the tree. For example, leaf 42 is the first choice at nonce 21 in a tree starting at zero, and at nonce 121 in a tree starting at 100.

## How long does the risk last?

| Safe's current nonce | Effect of a compromised leaf assigned to nonce 21 |
|---|---|
| Below 21 | A proposal for 21 may already be signed and retained. It cannot execute yet. |
| 21 | A 1-of-1 Safe could execute an unintended transaction. A 2-of-2 Safe still needs its other owner's approval of the same transaction. |
| Above 21 | The same leaf can no longer change the ordinary execution decision on this forward history. A reorganization could reopen the nonce before finality. |

[AdminOwner](../../contracts/src/safe/AdminOwner.sol) reconstructs the transaction hash and checks the nonce **in the signed transaction**. It does not consult the Safe's current nonce. The [Safe](https://github.com/safe-global/safe-smart-account/blob/v1.5.0/contracts/Safe.sol) uses its own nonce at execution. A successful read-only check can therefore outlive the ability to execute. The result does not cover external consumers that treat a signature check alone as authorization.

## What was proved

[Leaf](Flat/Safe/Leaf.lean) changes exactly one entry in the model's WOTS verification rule so any signature at that leaf passes. This deliberately assumes a worse outcome than merely observing two signatures. It also assumes no other key, verifier, hash domain or secret is compromised.

- Every changed transaction verdict requires the matching chain, owner, Safe, active slot setting, root, start, slot, nonce and choice of leaf.
- For identical inputs, every sequence of administrative and enrolment calls gives the original result. Device-message and Safe-approved-message checks are unchanged with the same approval state.
- Once the slot leaves its setting or a replacement tree is successfully enrolled for that Safe and slot, the original leaf cannot change any subsequent transaction verdict along that history. Enrolment under the same setting must advance the tree's start. It can leave a gap if the Safe has not reached that start yet.

[Effect](Flat/Safe/Effect.lean) plugs this owner into the [Safe model](Flat/Safe/Model.lean). A changed execution decision requires a changed vote in the threshold prefix. Required owners are distinct, and the other votes must pass the original checks. After the affected nonce, the same proposed execution at the same state gives the same answer with or without the assumed compromise. This comparison does not imply equal future balances, allowances or ownership after different transactions have executed.

[Examples](Flat/Safe/LeafTests.lean) show that the modeled change really can affect a 1-of-1 decision, can become relevant later for a future nonce, and still needs the other approval in a 2-of-2. [Forge tests](../../contracts/test/integration/SafeAdminOwner.t.sol) on Safe 1.4.1 and 1.5.0 use ordinary valid signatures. They check a spent nonce, replacement of the tree and a second required owner. No real signature forgery is assumed in the Solidity tests.

## What two D6 signatures disclose

The [D6 verifier](../../contracts/src/WotsVerifierD6.sol) requires 48 digits from 0 to 15 summing to 431. The [signer](../../core/src/wots.rs) outputs a chain value at each digit. A zero digit directly reveals that chain's starting value. At least 29 digits must be nonzero because 28 times 15 is only 420. Consequently one valid encoding has at most 19 zeros. Across two encodings, at most 38 of the 48 positions can show a starting value directly. [Disclosure](Flat/Safe/Disclosure.lean) checks this arithmetic for all such encodings.

**The ten remaining positions do not imply ten bits of security or any lower bound on forgery cost.** Intermediate chain values matter too. A forgery need not recover the complete private key. The [one-time requirement](https://www.rfc-editor.org/rfc/rfc8391.html#section-1) and [NIST's warning about reuse](https://doi.org/10.6028/NIST.SP.800-208) motivate treating the leaf as lost. Neither provides a D6-specific estimate.

The signer derives different chain secrets by key and chain index. The [browser core](../../core-wasm/src/lib.rs) derives the tree secret from device material, salt and the [tree context](../../core/src/admin_owner.rs). Independence depends on those derivations and the underlying cryptography. No theorem here establishes cryptographic independence, authentic chain finality, protection against a stolen seed or correctness of arbitrary Safe modules and delegatecalls.

Run the checks from the repository root.

~~~sh
(cd formal/flat-owner && python3 check.py)
(cd contracts && forge test --isolate --match-path test/integration/SafeAdminOwner.t.sol)
~~~

## D6 review brief

**Decision for the wallet today** — retire a suspected copied signer. The direct exposure counts below give no basis for a second use. See [signing and recovery](SIGNING.md).

Run `python3 disclosure.py` in this directory. The script counts accepted digit strings exactly and checks the calculation by exhaustive enumeration on a small alphabet. Assume independent uniform digest trials conditioned on the target sum, with independent encodings for the two messages. If A is the coefficient at the target in (1 + x + … + x¹⁵)ⁿ and Z the same coefficient for n − 1 digits, a specified digit is zero with probability p = Z/A. The expected number of directly revealed starting values is np for one encoding and n(2p − p²) for two. This needs independence between encodings only. An identical retry reveals nothing extra.

| Hash bytes / target | Mean digest trials | Mean starts, one / two | Verification chain steps | Signature bytes | Historical verifier gas |
|---|---:|---:|---:|---:|---:|
| 16 / 300 | 921.4 | 0.888 / 1.751 | 180 | 528 | 36.9k |
| 24 / 431 (D6) | 945.2 | 1.630 / 3.204 | 289 | 1,176 | 54.0k |
| 32 / 560 | 969.7 | 2.421 / 4.750 | 400 | 2,080 | 71.4k |

The sizes include the randomizer and omit the path and slot. Steps exclude the Merkle path. Gas is from the [November 4 hash size comparison](../../docs/decisions.md) for a previous validator at height 20. No current owner gas measurement or security ranking is implied. These means exclude adaptive message selection and give no bound on what intermediate chain values allow.

**Questions for independent cryptographic review**

- What published security argument applies to the actual [D6 signer](../../core/src/wots.rs) and [verifier](../../contracts/src/WotsVerifierD6.sol), including target-sum encoding, randomizer derivation and truncated hashes? State the assumptions for ordinary one-time use.
- What can be bounded after two different messages at a leaf? Separate random and adaptively chosen messages, classical and quantum assumptions, and an additional valid signature from recovery of secrets. State explicitly where no defensible bound is known.
- Check domain separation across leaves, trees, networks and same-context candidates. Does the [public seed rule](SIGNING.md#one-remaining-derivation-check) require a new version? Evaluate the effect of changes on existing registrations, compatibility and verification cost under identical benchmarks.

This is a local brief for review. Independent cryptographic assessment remains open.
