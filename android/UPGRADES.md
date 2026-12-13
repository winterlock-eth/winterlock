# Winterlock Signer upgrade checks

An update must keep the same application ID and approved signing certificate,
advance the version code and preserve private state. A label change is harmless.
Compare certificates against [release policy](release/policy.json) and verify
the [release bundle](RELEASE.md) on the computer before transferring anything.

| Installed build | Planned update | Accept only with |
| --- | --- | --- |
| Published admin 0.3.0, code 3 | 0.4.0, code 4 | `eth.winterlock.admin` and the existing release certificate |
| Companion preview 0.3.0-testnet.3, code 5 | 0.4.0-testnet.1, code 6 | `eth.winterlock.admin.testnet` and the same preview certificate for a lab update |

The packages install alongside one another. They cannot update one another.
A release signed with a different key cannot update a debug preview. Even two
debug builders may use different keys. The first public testnet certificate
still needs approval. Never ship a debug certificate or promise migration from it.

## Disposable Android 13 emulator

Use the [CI prerequisites](RELEASE.md), KVM and the SDK's default API 33 x86_64
image. From the repository root run

```sh
out=$(mktemp -d)
android/ci/checks.sh "$out"
android/ci/emulator-smoke.sh "$out/admin.apk" "$out/testnet.apk" "$out/upgrades"
```

CI installs the separate tester preview beside the admin and testnet builds,
checks two cold starts and verifies that both original packages remain installed.
For the upgrade tests CI builds two debug versions of the current code. Only the baseline debug build
overrides version information. This exercises Android package replacement and
state persistence. For a storage format change, also supply historical debug
APKs signed with the same test key as the replacement and instrumentation.
Replace the corresponding `*-before.apk` in the fixture directory. The test
fixtures and instrumentation live in a separate test APK.

The test writes a real approval log and, for the companion, Android Keystore
protected state using public test vectors. It stages and abandons an install,
upgrades in place, checks Android rejects a downgrade, compares saved responses,
checks refusal of a conflicting digest, signs the next fixture transfer and
retries the first. Both home screens must open twice after process restart.
The emulator uses ADB. Browser tests with the Rust phone stand-in exercise
a separate local chain. Neither proves a real phone can install a file offline.

## Physical release rehearsal

Use an expendable phone with a screen lock, disposable words, a local test
chain and no real funds. Keep the signer offline. Use the normal file manager
without developer tools. Check each release line separately.

1. For admin, verify the [published 0.3.0 APK](https://github.com/winterlock-eth/winterlock/releases/tag/android-v0.3.0)
   and the candidate signed with its release identity. Install the old version.
   For companion, use a matching test pair until a prior public release exists.
2. Pair by QR. Approve an operation and keep its request and response privately
   for comparison. Restart, retry the same request and compare the response.
   A different operation at the same number must be refused.
3. For companion, finish enrollment and one local payment. Confirm receipt.
   Keep the same extension profile and chain throughout the rehearsal.
4. Cancel the update before installation and repeat the replay checks. Try a
   differently signed lab build and confirm rejection. Verify the old app and
   state still work. Then choose **Update** with the correct APK and restart.
5. Check the installed version, paired identity, previous answers and conflict
   refusal again. On companion, retry enrollment and the original transfer,
   require the same signatures, then send another payment on the local chain.
   Confirm the next nonce, fresh one-time key and single settlement of each
   payment. Check a downgrade fails and the last answer remains available.
6. Record date, device model, Android build, package, both version codes,
   public APK hashes, prompts, connectivity and each outcome. Never include
   words, QR data, wallet identifiers or private logs.

If any check fails, stop signing and pause the release. Preserve the installation,
screen lock and app data. Do not clear storage, uninstall, restore an old snapshot
or create replacement keys. Words alone cannot recover the transaction key or
approval history. Investigate with a disposable reproduction before proceeding.

The physical upgrade from published 0.3.0 and the post-upgrade local-chain
payment are pending. Record them before claiming release compatibility.
