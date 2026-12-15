# Guard evidence and policy

[GuardReference](GuardReference.lean) connects a Lean model of [FlatTransactionGuard.preview](../../../../contracts/src/flat/FlatTransactionGuard.sol) to [External.reference](../../Flat/External/Consumer.lean) for a transaction on a sequential account. The starting inputs are the profile, registration stamp and history root from a live row and the evidence suffix of its approval. This proof covers the bytes and policy after those inputs have been selected.

## Inputs and outcomes

A deployed guard has a link cap from zero through 256. The guard checks the current transaction fact, role 5 and the full 32-byte profile identifier, in both modes.

* **Current only** requires cap zero and empty evidence. Preview ignores the root and the hook skips the history getter. The enclosing `_count` separately rejects a zero live stamp.
* **History** requires between one and the configured maximum number of 128-byte links, at most 32,768 bytes. Each link has four big-endian words in order, context, authority, acceptance and installation block number. Zero in the third word omits the second fact. The [decoder](GuardBytes.lean) checks size and divisibility before reading. Its round trip excludes trailing bytes.
* [Preview](GuardPreview.lean) distinguishes a policy rejection (`some false`) from a zero transaction hash or a zero registration or history hash reached during evaluation (`none`). Those zero hashes cause [Registration](../../../../contracts/src/flat/Registration.sol) to revert. A denied transaction fact stops evaluation before the evidence. A denied historical fact stops it before binding that link.

The Safe controls two independent mappings. `allowed[fact]` must be enabled. For each historical fact, `cutoff[fact]` must be zero or the installation block must be **strictly below** it. Both facts of a two-fact link use the same height and their own cutoff. The current transaction fact ignores the cutoff. [Preview](GuardPreview.lean) models both mappings and [approved_cutoffs](GuardReference.lean) derives the height constraint on every historical fact of an accepted opening.

## Binding the bytes to the reference path

The first supplied link is the oldest. Each step hashes the registration domain, prior stamp starting at zero, context and both fact words using the [owner's bindHash](../edit/Registration.lean). [GuardRecords](GuardRecords.lean) derives the four possible fact lists from the committed journal and shows the right fold on newest-first reference items agrees with [Edit.mix](../edit/EditOpening.lean). [GuardBinding](GuardBinding.lean) proves the reversed wire order gives exactly that digest. In parallel a second accumulator starts at zero and hashes the domain `keccak256("Winterlock.history.v2")`, prior history root, new registration stamp and installation block. The terminal history root must equal the live getter response. This leaves the signed stamp independent of when the installation is mined.

The supplied words can be arbitrary. The local `Bad` predicate extends the [reference binding argument](../../Flat/External/Stamp.lean) to raw four-word links, including contexts without a semantic opening. It checks for equal digests on differing inputs for either hash or a nonempty history prefix hashing to zero on the two paths compared. The history result explicitly excludes those cases. It requires the live stamp to equal journal replay at that registration name, with the same plan and group digest tables as the owner proof. Its separate `dated` premise requires the live history root to match replay using the installation heights assigned to those registrations. A receipt indexer must follow the canonical chain and refresh its opening after a reorg.

The filter is the account's own policy. Its decisions must agree with the guard's allowlist on the current transaction and the actual historical facts, whose hashes must be nonzero. `current_reference` needs only the current decision. `history_reference` additionally derives the exact canonical evidence bytes, live path and approval of every fact. `complete` proves that an available allowed opening within the cap passes if each prefix hash is nonzero.

The [reference limit](../../Flat/External/Consumer.lean) counts historical **facts**. The contract counts **links**. `exact_count` proves that the fact count is the link count plus the number of nonzero third words. A reference budget of at least twice the link cap suffices for the implication. A smaller budget needs its own bound on the actual fact count. The current transaction fact is checked separately.

## Check and scope

[GuardTests](GuardTests.lean) covers the 256-link maximum, over-cap input, partial links, denied facts, the absent second fact, zero-hash reverts, reordered pairs, late authority or acceptance, and a mismatched terminal root. [verify.py](../verify.py) checks these and the policy theorems with the other implementation proofs.

The [compiled guard check](../../guard/README.md) derives the required `preview ... = some true` premise from a successful ABI true return on either pinned local deployment. The [combined check](../../guard/README.md) follows each signature through the guard and derives the row responses for the pinned direct owner and member proxy. The [counted vote proof](BUNDLE.md) links the evidence to the exact signature under the stated Safe dispatch, state, code and forwarding conditions. Applying it to a particular history still requires reliable ordered receipts and the binding conditions above. Modules and message handlers are outside this result.
