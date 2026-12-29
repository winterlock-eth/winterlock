# The sources of the proved runtime

**The proofs in this folder's parent cover these files, not the contracts in `contracts/src/flat`.** The owner changed on 29 December 2026 ([D18](../../../docs/decisions.md)), and the proofs are not adapted yet. Until they are, the proof checks build this copy.

The files are `contracts/` as it was at commit `81b72ed8`: FlatSafeOwner with 19,629 runtime bytes, Keccak-256 `0xb521fdbe…546c`, the runtime the proofs name. [forge_inputs.py](../forge_inputs.py) takes them in place of the live files of the same paths. Every other input of the proof build comes from `contracts/`.

Do not edit these files. When the proofs cover the current owner, delete this folder and the checks read `contracts/` again.
