# Android diagnostic upgrade checks

**There is no supported wallet update.** Do not replace a working signer
with these diagnostic builds. No installed wallet is opened or migrated by
the activity.

## Disposable Android 13 emulator

The package IDs, version numbers and certificate policy remain unchanged.
The CI fixtures are two debug versions of the current code, built with the
same test identity. Only the baseline debug version overrides its version
metadata. These tests establish no compatibility with prior wallet data
or published releases.

| Package | Baseline code | Diagnostic code |
| --- | --- | --- |
| `eth.winterlock.admin` | 3 | 4 |
| `eth.winterlock.admin.testnet` | 5 | 6 |

The [CI harness](ci/emulator-smoke.sh) uses a fresh API 33 x86_64 emulator,
a separate ADB server and a disposable lock screen. It verifies the target
emulator and debug package metadata, stages and abandons an update, performs
an in-place replacement and checks that Android refuses a downgrade. The
separate preview package must install alongside both IDs. Each app must
show its own label on two cold starts, with **Signing disabled** in the plain package and
**Make new words** in the others.

[Instrumentation](signer/src/androidTest/java/eth/winterlock/admin/UpgradeCheck.kt)
runs each phase in a different process. Both package variants exercise the
real encrypted store and Android Keystore using a public synthetic record
in a separate directory and alias namespace. The fixture checks that a
committed snapshot and its alias survive restart and an exact retry. After
replacement it advances the state, checks retirement of the previous
alias and reopens the result. It never reads wallet files or signs requests.

Run only with the [CI prerequisites](RELEASE.md#candidate-checks) on a
disposable emulator. The [JVM storage suite](signer/src/test/java/eth/winterlock/admin/FlatD6StoreTest.kt)
and [local-chain job](ci/flat-phone.mjs) cover different host-only guarantees.
No physical-device upgrade or working Android signer is claimed.
