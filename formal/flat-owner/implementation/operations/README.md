# Successful paths through the compiled owner

For a successful execution from a fresh entry on a covered fork, [view_storage](Select.lean) proves that all 20 selectors other than the four below preserve storage at **every address**. This includes the two signature methods that call the verifier. The [signature proofs](../signature/README.md) derive their acceptance conditions.

[mutator_checks](Guards.lean) proves that each of the four remaining selectors has a returning verification helper on the initial storage, a nonempty sequence of storage writes and a returning manager helper on the final storage. [operation_paths](Select.lean) gives the more precise alternatives below.

| Selector | Returning helpers before writes, in order | SSTORE instructions | Returning helper after writes |
|---|---|---:|---|
| `configure` | manager, verify | 1 or 7 | manager |
| `edit` | allowed, verify | 7 | manager |
| `edit` | allowed, verify, valid, optionally verify again | 11 | manager |
| `reset` | optional manager, verify, verify | 14 | manager |
| `retireGroup` | manager, verify | 3 | manager |

The counts include repeated writes to the same slot and writes of the previous value. For example, [retirement](../retire/README.md) updates two words with three instructions. The optional initial manager check on reset is consistent with the separate recovery role. Establishing which arguments select each branch still requires following the stack.

## How to read the proof

* [Routes](Routes.lean) checks a finite table of possible paths against all 183 entries of the lifted program. It checks every branch and call against the callee summary and rules out successful early exits from internal calls. Lean checks the table in the kernel.
* [Trail](Trail.lean) constructs storage witnesses by induction over the successful structured execution. A helper marker records a returning execution at its entry storage. The proof traverses its body as well. A write records an actual SSTORE step. Unmarked steps preserve storage, including across STATICCALL on covered forks.
* [Select](Select.lean) follows the dispatcher from PC 0. [The build](../verify.py) compares the four selectors in order with the signatures in the compiled artifact. [Guards](Guards.lean) splits the resulting path around the write sequence.

The witness connects steps by equality of storage. It forgets stack and memory between steps. It gives no identity for the credential, digest, survivor or written slots. The alternatives bound the possible paths and need not all be reachable. The separate [edit proof](../edit/README.md) derives the permission checks for every edit. It derives the allocator bounds and connects both branches to an [Agile step](../edit/README.md#from-a-call-to-a-model-step) under explicit assumptions. For `configure` and `reset`, the profile admission and clean initial state still need their own storage proofs.
