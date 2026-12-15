# Stale rows, unused heads and registered profiles

[Reach.member](TagMember.lean) carries storage representation, signed history, live-key height bounds and the following storage facts through a successful call to the member. It uses the actual storage returned by the proxy. The facts cover the selected reads and future group heads.

| Fact | What it rules out |
| --- | --- |
| The row era is at most the current era. | A previously stored row cannot already carry the later era chosen by reset. |
| In the current era, the row epoch is at most its group epoch. | An old row cannot become current when group retirement increments the epoch. |
| The profile admission era is at most the current era. | A previous admission cannot become active merely because reset advances the era. |
| The two head words of each covered future group are still zero. | Reset cannot inherit a pre-existing group history at those slots. |
| The era is nonzero and each nonzero admission identifies its stored six-word descriptor. | A successful admission check cannot select an unregistered descriptor. |

These statements allow a later explicit write to the same row or profile. They concern stored credentials. They do not prevent an older off-chain copy of a key from producing signatures.

## Establishment and preservation

[Reach.initial](TagRuntime.lean) and [Registry.initial](RegistryAll.lean) start from the compiled member's deployment postcondition. The initial manager and its profile use era one. Untouched observed tags are zero. [Watched.post](TagAdvance.lean) covers both edit branches, including the cleared target, and all other successful methods. A stale row may have any epoch in an older era.

[Future.post](TagFuture.lean) checks only the chosen later pairs of era and group. Reset can jump over era numbers. The proof protects the head words for eras strictly beyond the one being initialized. [Reset.context_of_history](TagRuntime.lean) constructs the old row and admission bounds and the required zero words from the carried facts. Group retirement can use the epoch bound from [Tags](TagState.lean) for its historical lookup.

[Registry.post](RegistryAll.lean) preserves the identity of old descriptors and uses the exact six writes when a profile is enabled. A reset admits its heir using the checked pre-state descriptor. [Registry.voter](RegistryVote.lean) derives the stored profile ID for a successful signature call. [Registered.environment](RegistryEdit.lean) supplies the registration equality at an inspected manager. The environment still interprets the descriptor hash and live code. Byte identity for reference verification is a separate premise.

## Scope of the layout conditions

Choose the rows, schemes and future group heads needed for the calls in question. The per-call conditions include separation of the locations read from unrelated writes. These include the descriptor slots and future head words that the proof now tracks. For a profile retirement, the admission and permanent retirement entries for the same ID must be distinct. [admission_collision](TagCoverage.lean) proves that aliasing this pair yields two distinct Keccak inputs with the same hash.

The result does not assume that every possible mapping key has a distinct slot. It does not extend an existing history to arbitrary additional reads. The [signed history](../history/README.md), commitment and verifier conditions still apply.
