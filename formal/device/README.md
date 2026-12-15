# One-time signing and stateless signature budgets

The two pure state machines in [device](../../device/src/lib.rs) decide when a signer
must refuse, persist a record or sign. The [translation](extract.sh) covers the Rust
decision and replay code. The proofs assume that one history contains every release
for a key. They do not prove that a wallet or its storage supplies that history.

## Decision rules

- `device/src/onetime.rs`, one tree of one-time keys. A tree covers `nonces` nonces from `start`, two keys a nonce
  (indices `(nonce - start) · 2` and the one after it). `decide`: a nonce outside the tree is refused; a
  key of the nonce that signed this digest signs it again; otherwise the first key of the nonce that signed nothing
  records the digest first; when both signed other digests, it is refused. `read`: a key outside the tree, or one
  recorded twice, is damage.
- `device/src/stateless.rs`, the stateless key's signatures (enrolments, Safe messages) within a budget (`limit`):
  the digest recorded last signs again; past the budget, refused; otherwise recorded first. `read`: a record past the
  budget is damage.

Proved (`Device/CodeTx.lean`, `Device/OneTime.lean`, `Device/Stateless.lean`, `Device/KeylogRule.lean`):
- `OneTime.decide_spec`, `OneTime.read_spec`, `OneTime.new_spec`, and `Stateless.decide_spec`, `Stateless.read_spec`,
  `Stateless.new_spec`: the Rust functions return, without a panic, what the specifications give.
  `OneTime.decide_spec` assumes a tree of at most 2^39 nonces (40 levels), which `Tree::new`
  gives and `read` keeps; `OneTime.read_spec`, a list shorter than `usize::MAX`.
- `OneTime.safe`: from a tree just made, in every modeled run (writes that complete
  and are read in, writes that fail and leave any records behind, restarts that read everything again and stop the
  device for good on damage, signatures when `decide` says sign), every key of the tree signs at most one digest, and
  every signature given for a request at a nonce is by one of that nonce's two keys. `OneTime.two_per_nonce`: so of
  any three signatures at one nonce, two are of one digest.
- `OneTime.write_reads` and `OneTime.write_then_sign`: a record `decide` names reads in, and then `decide` signs with
  its key (one record a request). `OneTime.decide_two`: `decide` looks only at the tree's place and the nonce's two
  keys.
- `Stateless.safe`: from a key with no signature given, in every run of such a model, every digest the key signed is
  one of at most `limit` digests. `Stateless.write_then_sign`: one record a request.
- `KeylogRule.pickSlot_eq`, `KeylogRule.write_free`, `KeylogRule.sign_holds` and `KeylogRule.extension`: over a key
  log of formal/keylog's model and a tree of it, the machine that has read the tree's records from a tree just made
  (`KeylogRule.readAll_new`), refusing none of them, answers what formal/keylog's rule (`pickSlot`) answers: the same slot, whether the key
  already signed the hash, and the same refusals. A record it names is for a name the log holds nothing for, and a key
  it signs with holds the hash in the log: the conditions of the steps `app_safe` is about (`Keylog/Run.lean`'s check, its
  append only if absent, and its release only after reading back).

Not proved:
- **Between trees.** One machine is one tree. That two trees share no one-time key is the caller's: each tree's
  secrets come from the device's own random seed, the tree's place and height, and a random salt of its own (ERC-8499's
  stateful key seed: the place is its `context`, the salt its `instance`, the height in its key type), and the caller
  files each record under its tree.
- **The digest and the nonce.** That the digest is the hash of the transaction or message the device shows, and that
  the nonce the request states is that transaction's, is the caller's. A wrong nonce can spend a key for another nonce.
  Verifier enforcement of nonce binding is a separate obligation.
- **A repeat.** The digest recorded last is signed again without a count. That this uses nothing of the key rests on
  the signer: the same digest gives the same signature (the randomizer comes from the seed and the digest;
  `core/src/leansphincs_f.rs`).
- **The budget.** Each profile and implementation must choose a limit and account for all prior uses.
- **Integration.** The [signing qualification notes](../flat-owner/SIGNING.md) distinguish the
  browser on local Anvil from host tests of the Android and board storage designs.
  Passing these proofs does not qualify a device or allow a one-time tree to be restored.

## What a signing log can establish

The [one-time signing analysis](../flat-owner/SIGNING.md) explains why all disclosures of a leaf must be visible to the signer. The [bounded search](../system/README.md) reuses the device decision rule and exhibits failure after copying or rollback. The [flat signature proof](../flat-owner/implementation/history/README.md) checks the selected credential and nonce under its own chain and history assumptions.

A local log cannot establish that different chains have the same authority.
See the [cross-chain examples](../flat-owner/Flat/Local/Networks.lean) and the
[replacement procedure](../../docs/production.md#recover-a-network-that-missed-a-change).

## Building

```
cd formal/device
lake build                      # Lean 4.35.0 and the mathlib of formal/wots-evm; Aeneas's Lean library builds once;
                                # KeylogRule.lean imports ../keylog
lake env lean test/axioms.lean  # each main theorem: propext, Classical.choice, Quot.sound at most
```

To translate the crate again (after a change to `device/`): Aeneas and Charon nightly-2026.11.09 (`5a392f4`, the
revision `lakefile.lean` pins), with Charon's Rust nightly (nightly-2026-09-17 with rustc-dev), on the PATH, then
`./extract.sh`. It writes `Device/Types.lean`, `Device/Funs.lean` and `Device/SOURCES.sha256`; the proofs in
`Code.lean` and `CodeTx.lean` then show whether the change still computes the specifications. `extract.sh` translates
only each machine's `decide`, `read` and constructor and what they call, so the derived traits stay out and the
translation has no axioms.
