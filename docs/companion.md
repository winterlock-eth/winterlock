# Companion only on testnets

The browser can manage a Safe while a separate device holds both the admin key and the transaction key. The automated stand-in is the Rust [phone example](../android/testtool/examples/phone.rs) in the Android project. It reuses the phone's QR pairing and admin signing. The ESP32 would also need a new USB protocol for the current transaction keys and firmware changes.

**Use throwaway test data only.** The example automatically approves requests and stores test state on disk. It runs in a separate process on the test machine. This proves the exchange between the browser and the signer. It does not provide physical isolation. For a manual QR trial, see [Winterlock Signer (Testnet)](../android/README.md#testnet-companion). It requires a device check before relying on it even for a testnet demo. The default Winterlock Signer build and ESP32 firmware do not offer this profile.

## Run the journey

Follow the [app test setup](../app/README.md) with a prebuilt relayer. Build the stand-in at the repository root with `cargo build --locked --release -p winterlock-admin-tool --example phone`. From `app/`, run `npx playwright test --project=local e2e/companion.spec.ts`. After building the companion extension, run `COMPANION_PHONE=1 EXTENSION_DIR="$PWD/dist-extension" npx playwright test -c playwright.extension.config.ts extension-companion`.

The dev server offers **More options → Both keys on an offline phone (testnet)** during setup. To build an unpacked test extension, use `COMPANION_PHONE=1 npm run extension`. Ordinary builds hide the option. Builds that select a mainnet reject the flag. The example uses QR text over standard input and output. The [test driver](../app/e2e/companion.ts) provides disposable state and passes the QR strings directly, without using a camera.

1. Choose **More options → Both keys on an offline phone (testnet)**. The phone's `cold-setup` creates an independent transaction key and returns the two public identities. For a new personal wallet, the browser shows one request to pair the phone and enable payments. Check the five words, owner, slot, network and wallet address on both devices. The phone's `cold-pair` returns both signatures in one animated answer.
2. The browser verifies the admin pairing and the transaction key's certificate for the personal Safe. It stores the public certificate for the selected network. The phone keeps the transaction seed, salts and key-use log. After funding, the relayer can use that certificate to deploy the wallet and register the keys. The first transfer only needs a phone signature for the payment. Deployment and the relayer fee quote still happen before payment approval.
3. For each signature the browser sends the complete transaction. The phone derives the hash and records the one-time key use before releasing a reply. The browser checks the reply against its request, tree, nonce and reviewed hash before submission. A cancelled request submits nothing. Losing the phone state cannot be repaired by restoring browser storage.
4. The tests restart the phone process between requests. They check that the browser stores no signing keys, reject pairing and enrollment replies presented as payments, cancel, reload, repeat a signing request and verify the transfer by the recipient's balance change.
5. The local web journey also exercises both dapp message methods. It then uses a new browser and
   new phone state to replace the lost key in its original slot, checks the replacement on chain,
   waits for relayer confirmation, enrolls again and checks a second payment from the same Safe.

## QR requests and review

### Pair and enable payments

The combined request uses `ur:winterlock-companion-pair`. It includes an admin request to set
empty slot 1 in operation 1 and an enrollment for the same owner, device key and operation.
The signer independently derives the personal Safe address. The certificate is specific to the
displayed testnet and covers Safe nonces 0 through 511. The admin operation can apply across
networks. Neither signature authorizes a transfer.

The phone records the signed pairing first. It then reserves the enrollment in protected storage
and returns one `ur:winterlock-companion-paired` animation containing both replies. After an
interruption, scan the same request again on the same phone. The browser verifies both replies
before using the certificate. No contract or relayer API change is required.

For an older signer or a team Safe, select separate pairing before scanning the browser request.
Recovery and later device pairings keep the separate flow. On another Safe or network, the phone
reviews that enrollment independently.

### Standalone requests

The [request format](../android/rust/src/companion_wire.rs) uses one outbound QR with at most
800 bytes of data. The header binds the key, testnet, owner, Safe, slot and generation. Operation
0 enrolls a tree. Operation 1 carries a root and a complete transaction. The Android app decodes
ERC-20 transfers, recognizes Sepolia USDC and requires a second confirmation on unverified calls.
Moving the admin key remains disabled in this profile.

Operations 2 and 3 carry a zero start, the site's expected 32-byte message hash, one byte of
site-label length, the ASCII label, then the original personal text or a compact JSON tuple.
For typed data that tuple is `[primaryType, domainFields, messageFields]`. Each field is
`[name, type, value]` in declaration order, with all three elements strings. The site label
is unverified context. Only the displayed message data enters the [EIP-191](https://eips.ethereum.org/EIPS/eip-191)
or [EIP-712](https://eips.ethereum.org/EIPS/eip-712) hash. The phone hashes the data again and
refuses mismatches. Tree certificates and distinct message signatures share the device signature
budget. The extension verifies the signature against the paired key and asks the Safe to check
it before returning it to a site. The [automated stand-in](../android/testtool/examples/phone/companion.rs)
signs test hashes automatically. Use the actual Android app to test independent review.

## Lost phone

The recovery QR identifies two public keys, like setup, with a different UR type. The original
12 words restore the admin identity. The previous transaction key was random and cannot be
derived from them. The [replacement procedure](../android/README.md#recover-access-after-a-lost-phone)
keeps the original owner while changing its occupied slot to the new phone’s key. A stale
signing log must never be copied. Confirm replacement on every network and enroll a new tree.
Use only disposable test words. Physical device checks and production recovery remain open.
