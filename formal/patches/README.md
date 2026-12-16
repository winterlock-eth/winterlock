# Blanc patch

The bytecode proofs build on [Blanc](https://github.com/skbaek/blanc) at revision
`251128de090c5b14c655d9be5dfbc7dd35076a92`, the revision that `formal/owner-evm`, `formal/lsf-evm` and
`formal/wots-evm` pin in their `lake-manifest.json`. [blanc-extcodecopy.patch](blanc-extcodecopy.patch) applies to that
revision and adds `EXTCODECOPY` (opcode `0x3c`) to Blanc's lifter and checker. The pinned revision has no transfer for
this opcode. Its `scripts/lift/lift.py` stops with "Unsupported opcodes", and `Cert.check` rejects a certificate that
contains the opcode.

The flat owner needs the opcode. The FlatSafeOwner runtime uses `EXTCODECOPY` twice: `Profiles._plain` reads the first
byte of a profile's code, and `_genesisMaterial` reads the 32-byte key that follows a member's proxy. The FlatMember
creation code also runs `_plain`.

## What the patch changes

- `Blanc/Lift/Transfer.lean`: `liftRegularTransfer` maps `EXTCODECOPY` to `dropTransfer 4`, which pops four words and
  pushes none, like the existing `CODECOPY` row with one more argument. The lemmas about mapping and appending
  patterns get the matching cases. The new lemma `of_run_extcodecopy` states that a successful `EXTCODECOPY` pops
  exactly four words under either access schedule. The soundness theorem `ninstTransfer_run_lane` uses it for the new
  row.
- `scripts/lift/lift.py`: one table row, `0x3c: ".reg .extcodecopy"`. The lifter is Blanc's untrusted producer: it
  proposes certificates, and the Lean checker decides whether they hold.

The patch adds no axiom, no `sorry` and no assumption. `of_run_extcodecopy` is proved against Blanc's own EVM
semantics (`Rinst.run`), following Blanc's `extcodecopy_run_writesAt`. Lean's kernel checks the proof whenever Blanc
builds. The axiom checks still allow `propext`, `Classical.choice` and `Quot.sound` only. With the patch, the Blanc
modules that depend on `Transfer.lean` build again, and the verifier proofs build against them unchanged.

## How it is applied

[blanc.py](blanc.py) applies the patch to a Blanc checkout that Lake fetched. The script compares each file byte for byte
with the text at the pinned revision (read from the checkout's git objects) and with the patched text:

- files as fetched get the patched text;
- files that already have the patch stay unchanged, so a second run changes nothing;
- a checkout at another revision, other changed files, a file whose text matches neither version, or a missing checkout
  stops the script with an error. In that case, it writes nothing.

The checks run the script before Blanc is used:

- `check-proofs.py`: before each `lake build` of a project that pins Blanc, after `lake exe cache get` fetched the
  packages. With `SHARE_LAKE_PACKAGES=1`, the shared folder `formal/wots-evm/.lake/packages` holds the patched Blanc.
- `formal/flat-owner/check-proxy.py` and `implementation/verify.py`: before lifting or compiling. They apply the patch
  to the Blanc used by `owner-evm`, `lsf-evm` and `wots-evm`. Then they run `lake build --no-build` in those projects
  and stop if a build predates the patch. This prevents a module compiled against the fetched Blanc from being
  combined with the patched one. `implementation/creation/generate.py` checks that the Blanc it reads has the patch.
- `formal/lsf-evm/scripts/lift.sh` and `formal/wots-evm/scripts/lift.sh`: before lifting. These verifiers do not
  contain the opcode, so their certificates stay the same.
- [check-proofs.yml](../../.github/workflows/check-proofs.yml): the patch and `blanc.py` are part of the Lake caches'
  key, so CI never restores a Blanc built without the patch or with an older version of it. The last check confirms
  that the Blanc kept in the packages cache has the patch.

To build one of the three projects by hand, apply the patch between fetching and building:

```sh
cd formal/owner-evm
lake exe cache get
python3 ../patches/blanc.py .   # or, with no argument, every project that pins Blanc
lake build
```

`python3 formal/patches/blanc.py --check` changes nothing and fails unless each Blanc has the patch. Lake reports
`blanc: repository has local changes` on each build of a patched checkout. Lake can fetch Blanc again after the
packages folder is deleted, but leaves the patched files at the pinned revision unchanged, including during
`lake update`. A new fetch has the original text, and the checks apply the patch again before building.

## Changing the Blanc revision

Lake cannot check out a new revision over the patched files. It stops with "Please commit your changes or stash
them". Restore them first:

```sh
git -C formal/wots-evm/.lake/packages/blanc checkout -- Blanc/Lift/Transfer.lean scripts/lift/lift.py
```

With an unshared packages folder, run the command in each project. If the new revision includes the change, remove
this folder and the calls to `blanc.py`. Otherwise, port the patch to the new revision and update `REVISION` in
`blanc.py` and this file. Until you do, the scripts stop on any project whose manifest pins another revision.
