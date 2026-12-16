# ERC-8373 vectors in Winterlock terms

This directory translates the conformance vectors of ERC-8373, "Post-Quantum Anchored Key-Binding" (Draft), into scenarios for Winterlock's flat owner (`FlatOwner`, `FlatSafeOwner`, `FlatMember`) and its transaction guard (`FlatTransactionGuard`). `contracts/test/flat/Erc8373Vectors.t.sol` runs every translated scenario in local Forge state, on Safe v1.4.1 and v1.5.0.

These are test results. The owner and the guard with the history dated by block time (`block.timestamp`) are tested, not proved.

## Sources

ERC-8373 authors: Tiago Merlini, babyblueviper, Pavlo Tvardovskyi, Matthias Hauser, Faisal Firdani.

| Set | File | Commit of `ethereum/ERCs` | Git blob |
|---|---|---|---|
| cutoff | `assets/erc-8373/pq-key-binding-v1.cutoff-vectors.json` | `5653da1b018f9e1a54eb18cb425ab7de2f34cff4` (master) | `16b568c3867557d7745f4b9611bdc780d4cbe3f9` |
| rotation | `assets/erc-8373/pq-key-binding-v1.rotation-vectors.json` | `5653da1b018f9e1a54eb18cb425ab7de2f34cff4` (master) | `37d15f9dc519ecb07b333264480a9e0d3f3e06c6` |
| revocation | `assets/erc-8373/pq-key-binding-v1.revocation-vectors.json` | `5653da1b018f9e1a54eb18cb425ab7de2f34cff4` (master) | `1bbf648b7f4deddca94d24c1868f9e1d5c8577bf` |
| successor_paths | `assets/erc-8373/pq-key-binding-v1.successor-paths-vectors.json` | `3308489354dfdb6ba305ca12db3ff5aad1d2549d` (head of the open pull request ethereum/ERCs#2361) | `81f00e053db1bcf4f402c1a6bf0c7be706363ac3` |

The specification text read for the translation is `ERCS/erc-8373.md` at the same two commits (blobs `4304718a532b7a3f49077050f0dfef9c22b29db1` and `be341c1fac99f444c66e8ec7c275171e16f9ceef`). The three v1 vector files are the same at both commits.

The ERC-8373 text and its assets are released under CC0 1.0 (the ERC's Copyright section and the repository's `LICENSE.md`). `cases.json` copies each case's name and its `expected` (and `expected_artifact`) members from these files.

## Files

- `generate.py` checks each vector file against its git blob and each case against the name and content digest in its mapping table, then writes `cases.json`. It uses the Python standard library only.
- `cases.json` has one entry per vector case: the source, a status, a one-line justification, and for a mapped case or a difference the Winterlock scenarios with the expected result.
- `contracts/test/flat/Erc8373Vectors.t.sol` reads `cases.json` and runs the scenarios.

## Results

| Set | Cases | mapped | difference | no counterpart | failing | Scenarios run |
|---|---|---|---|---|---|---|
| cutoff | 53 | 26 | 2 | 25 | 0 | 29 |
| rotation | 7 | 7 | 0 | 0 | 0 | 7 |
| revocation | 6 | 5 | 1 | 0 | 0 | 7 |
| successor_paths | 60 | 2 | 2 | 56 | 0 | 4 |

- **mapped**: the runner checks the ERC-8373 decision: ADMIT or `admit` means the payment counts, REJECT or `refuse` means it is refused.
- **difference**: Winterlock answers differently on purpose, and the runner checks Winterlock's answer.
- **no counterpart**: the case turns on a concept that Winterlock does not have.
- **failing**: the case is mapped but Winterlock does not give the ERC-8373 decision. No case has this status.

Only the decision is compared. The ERC's `resolved`, `rule`, `resolution_reason` and `evidence` members have no counterpart.

## Mapping rules

- **Identity.** One member's row 0 (the slot) stands for an ERC-8373 identity. Its genesis key L0 has the legacy profile L, the member's built-in leanSPHINCS-f. L plays the part of the classical key. Profile M, a symbolic test profile, plays the part of the bound PQ keys.
- **Binding.** A binding anchored at B is the slot's key moving to an M key at time B:
  - the first binding is a rotation from L0 to M0, which installs a link with authority Grant(L) and acceptance Possession(M);
  - each later binding is a rotation by the previous M key;
  - a successor after a revocation is installed by a second manager.
  - "pre_baseline" means that the slot still holds L0.
- **Artifact.** An artifact anchored at t is a grant installed at time t by the slot, signed by the slot's key. The grant gives the device row a one-time key of profile T, scoped to the Safe. The device then votes on a payment from a Safe whose only owner is the member.
  - ADMIT means that the payment counts.
  - REJECT means that the vote is refused, either by the owner (when the grant is refused, or the device row is empty) or by the guard (`PolicyDenied`).
- **Cutoff.** The consumer cutoff C is the guard's cutoff on the fact Grant(L): a link of that fact passes only if it was installed before C. The guard allows the facts Bootstrap(L), Grant(L), Grant(M), Possession(M) and Transaction(T), with no other cutoff, and at most 8 links.
- **Companion.**
  - Before C, ERC-8373 admits an in-force artifact with or without a companion, so the grant is signed by the slot's key.
  - After C, a valid companion under the in-force key is a grant signed by that key.
  - An invalid companion, or one under a key the slot does not hold, is a grant with that signature, and the owner refuses it.
- **Revocation.** A revocation at R is a second manager (row 1, profile M, granted by L0 at time 1) removing the slot's credential at R. A second revocation of the same binding is a removal that the owner refuses, because the slot is already empty.
- **Same time.** Events in one second run in this order: bindings, then removals, then the artifact. The exceptions are the difference cases, which run both orders.
- **Missing proofs.**
  - An unavailable chain (bindings `null`) is a vote that carries no path.
  - An artifact whose anchor time is not established is a grant installed at t+1, with a vote whose path states t.
  - In both cases, the runner also checks that the path as recorded counts.
- **Successor paths.** A case is mapped as follows: the member is created at time 1, the slot moves from L0 to M0 at the tip's anchor time, M0 signs a rotation to M1 at the binding's anchor time, and M1 grants the device key in the same second. The rotation carries M0's signature only when `continuity_signature` is `predecessor_pq`, and M1's possession proof is valid only when `possession` is `verified`.
- **Times and order.** The member is created at time 1. Every step runs at its own time (`vm.warp`). The runner checks each installation's facts and time against the case file, builds the vote's path from the logged installations, and checks that `preview` and the Safe execution (`checkTransaction`) give the same answer.

## Deliberate differences

- **One key per slot (`replacement`).** A rotation replaces the slot's key, and a grant carries one signature, by the issuing slot's live key. This is why "no companion after the cutoff" has no counterpart (cutoff 3), and why a grant signed by a replaced key is refused at any time.
- **Order within one second (`same-second`).** Winterlock orders a history by its hash chain, that is, by execution order, not by time. A grant executed before a removal in the same second counts. A rotation may follow the previous one in the same block. ERC-8373 refuses an artifact at t == R, and a successor anchored at its predecessor's time. Cases: cutoff 15, revocation 2, successor_paths held_rotation_admission 7 and 8.
- **No rule that a binding exists (`no-binding-rule`).** The guard judges a vote from the voter's own path. A grant by L0 before the cutoff counts even if the slot never moves to M. ERC-8373 refuses an identity with no binding. Case: cutoff 16.
- **Live state (`live-state`).** A vote counts only while the voting credential is live when the vote executes.
  - A reset, a group retirement or a profile retirement ends the credentials it covers, including those granted before it.
  - Removing an issuer alone does not end the credentials it granted. This matches the vectors.
  - No vector exercises this.
- **Migration before the cutoff (`migration-before-cutoff`).** The move from L to M is itself a link with authority Grant(L), so it must be installed before the cutoff on Grant(L); otherwise every path through it is refused. In ERC-8373 the cutoff applies to artifacts, and an artifact in force under a binding anchored after the cutoff is admitted with a valid companion. No vector exercises this.
- **Settings read at the vote (`current-policy`).** The guard applies the Safe's allowed facts and cutoffs, as they are when the vote executes, to every link of the path. A fact the Safe stops allowing refuses links of that fact whenever they were installed. A changed cutoff corresponds to a new configuration in ERC-8373. No vector exercises this.

## Concepts with no counterpart

| Concept | Cases |
|---|---|
| Statement schema namespace | cutoff 1 |
| Companion as an optional second signature | cutoff 3 |
| A signature present but not checked | cutoff 6 |
| Delayed activation (`activated_at`) | cutoff 17–20, 29, 39–50 |
| Bindings without an anchor | cutoff 21, 22, 25 |
| Revocation anchored before its target | cutoff 51, 52 |
| Succession of ownership through a registry transfer | successor_paths succession 0–10, 16, 18, 30 |
| Registry ownership of a rotation, and held rotations | successor_paths succession 20–22, rotation_resolution 0–4, held_rotation_admission 0–6 |
| Terminal records and fleet recovery | successor_paths succession 11–15, 17, recovery_distinct_key 0–4 |
| Finality of anchors as a decision input | successor_paths succession 28, 29, 31, anchor_finality 0–8 |
| Registry positions and chain IDs | successor_paths succession 19, 25–27 |

On recovery_distinct_key 1: Winterlock's reset refuses a successor key equal to the releasing credential's key. It does not compare the successor with the key of the manager it replaces.

`cases.json` gives the one-line reason for each case.

## Regenerate and run

Download the four vector files into a new, empty directory outside the repository. Run Python on them with `-I`.

```sh
cd contracts
V=$(mktemp -d)   # a new, empty directory for the downloads
for s in cutoff rotation revocation; do
  curl -fsSL -A thread-check -o "$V/pq-key-binding-v1.$s-vectors.json" \
    "https://raw.githubusercontent.com/ethereum/ERCs/5653da1b018f9e1a54eb18cb425ab7de2f34cff4/assets/erc-8373/pq-key-binding-v1.$s-vectors.json"
done
curl -fsSL -A thread-check -o "$V/pq-key-binding-v1.successor-paths-vectors.json" \
  "https://raw.githubusercontent.com/ethereum/ERCs/3308489354dfdb6ba305ca12db3ff5aad1d2549d/assets/erc-8373/pq-key-binding-v1.successor-paths-vectors.json"

python3 -I test/fixtures/erc8373/generate.py --vectors "$V" --check test/fixtures/erc8373/cases.json
python3 -I test/fixtures/erc8373/generate.py --vectors "$V" --out test/fixtures/erc8373/cases.json   # rewrite
forge test --match-path test/flat/Erc8373Vectors.t.sol -vv
```

`--check` exits with status 1 if `cases.json` differs from the generated file. The generator stops if a file or a case differs from the pinned one. The test logs one line per scenario and fails if any scenario gives another result than `cases.json` expects. Run `contracts/setup.sh` first in a fresh checkout.
