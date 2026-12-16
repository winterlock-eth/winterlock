# Successful paths through the compiled owner

For a successful execution from a fresh entry on a covered fork, [view_storage](Select.lean) proves that all 21 selectors other than the four below preserve storage at **every address**. This includes the two signature methods that call the verifier. The [signature proofs](../signature/README.md) derive their acceptance conditions.

[mutator_checks](Guards.lean) proves that each of the four remaining selectors has a returning deadline check and a returning verification helper on the initial storage, a nonempty sequence of storage writes and a returning manager helper on the final storage. [deadline_check](Guards.lean) proves that the deadline helper returns only when the block time is at most the low 64 bits of its argument (`Expired` otherwise). [operation_paths](Select.lean) gives the more precise alternatives below. "deadline" is the helper `_current`.

| Selector | Returning helpers before writes, in order | SSTORE instructions | Returning helper after writes |
|---|---|---:|---|
| `configure` | manager, deadline, verify | 1 or 7 | manager |
| `edit` | deadline, allowed, verify | 8 or 9 | manager |
| `edit` | deadline, allowed, verify, valid, optionally verify again | 8 or 9 | manager |
| `reset` | deadline, deadline, optional manager, verify, verify | 11 or 12 | manager |
| `retireGroup` | manager, deadline, verify | 2 | manager |

The counts include repeated writes to the same slot and writes of the previous value. Read from the code, not proved here: a configuration writes the profile's status word, and for a profile that is not built in also the six words of its table entry. An edit writes the group head (two words), the five words of the row (or clears them) and the dated history root. A reset first writes the era, the plan hash and the new profile's status word, then installs its root as an edit does. The optional ninth (or twelfth) write is the `_rootWritten` flag in slot 0, set whenever row 0 is written or deleted: a new SSTORE path of this runtime. The genesis is computed from the key in the member's code: row 0 of era 1 until that flag is set, the head of group 0 in era 1 until it is first written, the plan hash while the era is 1. The first head write of group 0 in era 1 continues from the computed genesis head and stores the result through the same instructions as every other head write; a retirement of group 0 stores the epoch after the computed one. A retirement writes the two words of the group head. The optional initial manager check on reset is consistent with the separate recovery role. Establishing which arguments select each branch still requires following the stack.

## How to read the proof

* [Routes](Routes.lean) checks a finite table of possible paths against all 238 entries of the lifted program. It checks every branch and call against the callee summary and rules out successful early exits from internal calls. Lean checks the table in the kernel.
* [Trail](Trail.lean) constructs storage witnesses by induction over the successful structured execution. A helper marker records a returning execution at its entry storage. The proof traverses its body as well. A write records an actual SSTORE step. Unmarked steps preserve storage, including across STATICCALL on covered forks.
* [Select](Select.lean) follows the dispatcher from PC 0. [The build](../verify.py) compares the four selectors in order with the signatures in the compiled artifact. [Guards](Guards.lean) splits the resulting path around the write sequence.

The witness connects steps by equality of storage. It forgets stack and memory between steps. It gives no identity for the credential, digest, deadline, survivor or written slots: which calldata word reaches the deadline helper is for the proof of each method. The alternatives bound the possible paths and need not all be reachable. The separate [edit proof](../edit/README.md) derives the permission checks for every edit. It derives the allocator bounds and connects both branches to an [Agile step](../edit/README.md#from-a-call-to-a-model-step) under explicit assumptions. For `configure` and `reset`, the profile admission and clean initial state still need their own storage proofs.

## Changes for the runtime of 05870c16

* Entry numbers: `_manager` 90 → 119, `_verify` 92 → 122, `_allowed` 123 → 169, `_valid` 125 → 171; new marker `current` for `_current` (entry 168, PC 0x16b2). The certificate has 238 entries (was 184) and the dispatcher entries are 213 to 237.
* `mutator_checks` has one more conjunct, first: the deadline helper returned on the initial storage. The other conjuncts are unchanged in meaning and order.
* New result `deadline_check`.
* Write counts: configure 1 or 7 (unchanged), edit 8 or 9 (was 8 for a deletion and 12 for an installation), reset 11 or 12 (was 15), retireGroup 2 (was 3). Packed rows and status words remove writes; the `_rootWritten` flag adds the optional one.
