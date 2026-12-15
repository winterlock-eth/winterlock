# Chromium package verification

**Publication is disabled.** The current build displays an unavailable notice. Treat the store-format ZIP as a packaging test. Do not upload it, update a listing or replace an installed wallet with it.

The [normal build](../README.md) creates two Chromium packages at the same commit.

| Package | Expected layout |
| --- | --- |
| `winterlock-extension-<version>.zip` | Unpacked build in a versioned folder with its development identity |
| `winterlock-extension-<version>-store.zip` | Files at the archive root and no manifest `key` |

## Check a candidate

1. Use a disposable browser profile. Check the version and first 12 commit digits in the Chromium manifest against `build.json`.
2. Verify the SHA256SUMS file against the value from the trusted preparation job. In the candidate directory run `sha256sum --strict -c SHA256SUMS`.
3. Extract the store ZIP into an empty directory. Confirm `networks.json` contains empty `ids`, `mainnets` and `testnets` arrays. The package must have no content scripts, site provider, signing workers or WebAssembly.
4. Load that directory as an unpacked extension. Click Winterlock. The side panel must say wallet access is unavailable and public networks are disabled. Navigation to a wallet route must leave access closed.
5. For automated checks of the exact Chromium and Firefox ZIPs, use [the preparation workflow](SUBMISSION.md). The [local Anvil exercise](../README.md#local-wallet-exercise) uses a separate temporary extension.

Before any future release, review the actual package, permissions, privacy disclosures, listing text, screenshots, reviewer instructions and distribution settings together. Capture new assets from the reviewed build.
