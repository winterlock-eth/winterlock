# Winterlock Signer for Android

Winterlock Signer runs on a dedicated Android phone kept offline. Enter the owner’s 12 words only on that phone.
By default it signs the admin key's operations only: setting device slot 1 to 3 to a key (or to empty), and
replacing the admin key (keeping the devices, or emptying their slots). The optional
[testnet companion](#testnet-companion) also holds a separate transaction key.

**Testnet only.** The admin messages and the owner's address follow AdminOwner
(`contracts/src/safe/AdminOwner.sol`, and `formal/owner/README.md`, "The contract"). It is on
Sepolia for tests, `formal/owner-evm` proves its bytes against the model (on Prague to BPO2, not
Amsterdam), and it is not audited. Its address, and with it every owner's, moves with any change
to its bytes.

## Key versions and recovery

New words, including moves to new words, use ERC-8499 EVM (`slip44:60`). Write that label and
the full address beside your words. If the admin key moved, keep the original owner address as
well. Older backups use the direct path. See [derivation and recovery](../docs/erc8499-recovery.md).

Typing the words or scanning a SeedQR checks both versions offline. The phone compares the
public keys with its signing history, including a pending move. With an empty history, choose
the matching address and key version from your backup. If the key moved, its original owner
can differ from the address derived from the words. Stop if you cannot identify the right key.
Never clear the signing history to bypass a mismatch.

## Testnet companion

Use **fresh disposable test words and test assets only**. The optional companion build
installs separately as **Winterlock Signer (Testnet)** (`eth.winterlock.admin.testnet`). Keep the
phone offline. Use a secure lock screen. Unlock with a PIN or password within 15 minutes of signing.
If Android requires new authentication, leave the app, lock and unlock the phone, then start a
new session. Never use the same admin words on two active devices or in both app variants.

### Pair and sign

1. Make new test words, write them down and pass the backup check. Continue past the admin QR.
   Select **Testnet companion → Pair or show this phone's key**. The first use generates an
   independent transaction key. Record the owner, slot and public key for later comparison.
2. In a clean browser profile choose **Companion only**. Scan the phone's setup code. On the
   phone use **Scan pairing request**. Compare the owner, slot, operation number and five words.
   For a new personal wallet, also compare the network and wallet address. Choose **Pair and
   enable payments** and scan the animated answer with the computer. This approves the pairing
   and prepares the phone's keys for the first 512 transaction numbers. It sends no payment.
   Pairing can apply across networks. The payment keys apply only to the displayed wallet and
   network. Choose separate pairing in the browser for a team Safe or an older phone app.
3. Fund the wallet address with disposable test assets. The browser can use the saved certificate
   when it creates the wallet. For the first transfer on that network, approve just the payment.
   Separate pairing, another wallet or another network may require an enrollment first.
   For each request choose **Testnet companion → Scan a transaction, enrollment or message**.
   After leaving the app, enter the same words on the same phone to resume. Check network, Safe
   and owner. For enrollment verify the nonce range. For payments verify the recipient, amount,
   nonce, gas, gas price, refund token and receiver before signing. Compare the full details
   independently. The offline phone cannot verify chain state, contract behavior, fees or the site.
4. Approval records a reservation before signing. After an interruption review the identical request
   again to obtain the same signature. A different transaction for that nonce consumes the second
   and last key in this tree. Either signed version could execute.

### What the phone reviews

- A single QR carries at most 800 bytes of request data. The signer accepts Sepolia, OP Sepolia
  and Arbitrum Sepolia. The paired development browser package enables Ethereum Sepolia only.
- Plain ETH transfers and cancellation by an empty zero-value call to the same Safe.
- ERC-20 `transfer(address,uint256)` displays the contract, recipient and raw amount. The phone
  recognizes the pinned Sepolia USDC address and its six decimals. Only ETH and this USDC
  are accepted for gas refunds. Other transfer selectors matching the ERC-20 form require the
  additional unverified-call review. Never infer a token's identity from its selector.
- Other direct contract calls show target, ETH value, selector and every byte of calldata.
  Unverified calls require a second confirmation. Decline any call you cannot interpret.
  Delegatecalls, zero-address targets, owner calls and Safe self-calls other than cancellation
  are refused. MultiSend batches that require delegatecall are outside this build.
- For a deployed single-owner Safe, printable ASCII personal messages (including line feeds)
  and flat EIP-712 typed messages are hashed again on the phone. The displayed site label is
  supplied by the computer. It is not authenticated. A signature can authorize a login or asset
  spending. Binary messages, 32-byte personal messages, digest-only requests, nested structures,
  arrays and missing or mismatched chain IDs are refused. Typed fields can be printable strings,
  addresses, unsigned integers, booleans or bytes. The browser verifies the answer against the
  paired key and the Safe before returning a signature.

### Recover access after a lost phone

The original 12 admin words restore the owner. **They cannot reproduce the old random
transaction key, tree salts or signing log.** Recovery replaces that key in its existing slot.
Never roll back or copy an old signing state. If the words may be compromised, the admin key
has moved, or an admin operation remains unresolved, stop. This procedure assumes exclusive
control of the original admin words and an unchanged admin identity.

1. On a fresh offline test phone enter the original words. Open **Testnet companion → Recover
   a lost phone**. Check the owner against your records, then show the recovery code.
2. In a fresh browser profile select **Companion only** and scan the recovery code. Check the
   owner and choose the lost phone's occupied slot, even if other slots are free. Compare its
   previous public key against your records. Scan the replacement request on the phone and
   approve only the expected slot and keys.
3. Scan the answer on the computer. A signature alone does not revoke the previous key. Wait
   until each network has applied the replacement. Verify other slots do not hold the same old
   key. Rejoin the original Safe and enroll a fresh signing tree for the new phone. If the relayer
   says the admin operations are still on their way, wait for it to confirm inclusion and retry
   enrollment in the same browser. Once joined, verify a small test transfer. If the relayer is
   still accounting for the setup cost, wait and select **Review** again. Keep the prior device
   retired.

### Rebuild

Both builds require opt-in. See the [extension instructions](../docs/companion.md) and the
[Android prerequisites](#build).

```sh
cd android
./gradlew -PcompanionPhone=true assembleDebug testDebugUnitTest lintDebug
cargo test --locked --release -p winterlock-admin -p winterlock-admin-tool --all-targets
```

The debug APK is `signer/build/outputs/apk/debug/signer-debug.apk`. A later default build overwrites
this path. Use this build only for isolated testing.

For a separate installation on invited testers’ phones, run
`./gradlew --dependency-verification strict -PcompanionPhone=true -PtesterPreview=true :signer:assembleRelease`.
This produces an unsigned, non-debuggable preview under `signer/build/outputs/apk/release/`.
Its package is `eth.winterlock.admin.testnet.preview`. Sign it with a dedicated preview
certificate and verify it before sharing. Keep signing material outside the package.
This installation has its own data and cannot update either of the other variants.
Pair it with a Sepolia extension built with `COMPANION_PHONE=1` and `VIRTUAL_BOARD=0`.
Use new test words and disposable funds. Give feedback through the extension on the computer.
The offline phone does not contact GitHub.

### Storage and failure handling

Flat D6 remains disabled in all APKs. The [offline signer tests](../formal/flat-owner/SIGNING.md#offline-signer-tests)
exercise this store with a host helper and disposable sealing keys. The [encrypted store](signer/src/main/java/eth/winterlock/admin/CompanionStore.kt) can run independently of pairing and the native bindings. The [transfer review](rust/src/companion_transfer.rs) takes the Safe, owner and chain. Host tests use it with the same immutable transaction that the [offline D6 signer](../core/README.md#offline-d6-review) reserves. The following behavior describes the existing testnet companion.

The phone generates an independent random transaction seed and a fresh salt per tree.
New encrypted state uses version 2 (EVM). Existing version 1 state keeps direct derivation
and its original signing history. The admin key and payment key may use different versions.
Older apps cannot open version 2 state. Android
Keystore seals the seed, salts, certificate budget and one-time use history together with
AES-GCM in `noBackupFilesDir`. The app locks updates, syncs the replacement file and directory,
authenticates its contents, retires the previous sealing key and reads the reservation back
before signing. A stale review cannot overwrite newer state. Rolling back just the ciphertext
after a successful signature fails because its sealing key has been deleted. This depends on
Android storage and Keystore semantics. Secure hardware is device-dependent. A compromised OS,
a complete rollback including Keystore, and rollback of the separate admin list are outside
these guarantees.

The phone reserves the last one-time key at each nonce for a zero-value call to the Safe
with empty data. It checks its own log even when a QR reply never reached the browser.
The same transaction hash can be signed again without a new use. Coordinate the exact
cancellation hash, including the refund, with the other Safe owners.

The Rust interoperability test uses the extension’s QR collector and verifies tree, transaction
and message signatures. JVM tests use the generated bindings, synthetic camera frames and
a temporary key ring. Before relying on a particular phone, exercise both camera directions,
cancellation, reboot and retry, screen-lock expiry, Keystore persistence, invalidation and
replacement of the lost slot. Always check the selected network and recipient balance.
Production recovery has not been validated.

## What it does

- **New words.** 12 words from the phone's `SecureRandom`, written down on paper, then three of
  them typed back as a check. The app then shows the admin key's QR code
  (`ur:winterlock-admin-key`: the key and the owner's address) and the owner's address, with its
  first 8 and last 8 characters set apart.
- **My words.** Typed on the app's own keys, never the system keyboard, which can learn what is
  typed. Four letters are always enough. Once the letters fit one word, it shows in full and
  takes the rest of its letters too, so typing a whole word never runs into the next one. They
  can also come from a SeedQR, the standard kind (digits) or the compact one (21 by 21).
- **Sign.** Scan a request (`ur:winterlock-admin-request`). The phone shows it in plain words: the
  slot and the device key with its five-word check code, or the update. It also shows whether the
  owner is the one these words made, and the number. The answer is an animated QR code
  (`ur:winterlock-admin-signature`, fountain-coded parts of 200 bytes). It holds the operation with
  any key filled in, the admin key and its 4,660-byte leanSphincs-f signature. It also holds the
  new key's signature when this phone made the new words.
- **One operation per number, by the board's rules.** The phone keeps a list of what it signed as
  the board keeps its log: one run of the admin device's rules (`device/src/admin.rs`;
  `formal/device` proves of that code that a key signs one digest per number and that all its
  signatures are for one owner. That the phone runs these rules, through `SignedLog`, and
  `verdict`, `log_records` and `recorded` in `rust/src/lib.rs`, is tested, not proved), replayed
  line by line each time the list is read. It serves one admin key, the first words
  that sign here, and the new words it moves to; other words sign nothing until the list is
  emptied. The key signs for one owner: the one its words make, or the one it became the admin key
  of. A request under a number the key signed another operation for is refused before it is shown
  to sign: the phone says what it signed there and shows that answer again, and the computer hands
  it in. The same request again is signed again. Each answer goes in the list, the storage has it,
  and the list read back holds it, before the answer is shown: the whole new list is written to a
  file of its own, synced, renamed over the list, and the folder synced, so a cut leaves the list
  as it was. A leftover file of that kind is deleted, unread, when the rename fails and at the
  next start, so outside the app's memory a signature exists only in the list. "What this phone signed" lists the
  session key's operations, newest first, and shows any answer again.
- **A move to new words.** The phone makes the new words, both keys sign the update, and the list
  takes one line for it. Until the move ends the old words sign nothing else, and the same request
  shows that answer again. It ends when the new words are typed on the phone and the member says
  the move was handed in (from then on they are the list's admin key, and the old words sign
  nothing here), or when the member abandons it because its number went to another operation.
  The phone reads no chain: it takes the member's word that the move was handed in, or that its
  number went to another operation. On a chain that hasn't applied the move the old words still
  count, and new words of an abandoned move still become the admin key on a chain where that move
  is handed in: both papers are kept.
- **After the list is emptied** the words start again at the owner they make. Words that became
  another owner's admin key learn it again as they did first: the phone signs, as the new key, the
  update that made them the admin key (the same operation, the same answer).
- **A damaged list signs nothing.** Every line carries a check (keccak-256 of the rest), and the
  list ends with a line that counts the records and hashes them all, so a byte changed, a line
  taken out or the file cut short is found. The list reads only as it was written. If it doesn't,
  the phone can't tell which numbers it signed for, so it signs nothing for any words and says how
  to empty the list: clearing the app's data, which sets the phone up again. Like a new phone, it
  then no longer knows what it signed: under a number it signed for before, it could sign another
  operation. Clear it only once the computer has handed in every answer the phone gave.
- **After clearing, the recommended next step** is that the first thing the phone signs is the
  move of the admin key to new words: a signer that lost its list signs one thing, its own
  replacement, and the new key's list is complete from its first number. Words that became another
  owner's admin key sign one thing before it: the update that made them so, again. It gives the
  same answer as before and tells the phone its owner. Signing the move first limits the exposure
  to the move's own number; it doesn't close it, since an earlier operation under that number may
  have been recorded and never handed in. The extension's move screen asks for it ("Move your admin
  key to new words"): the phone makes the new words and signs with both keys, or the new words go
  on a board, which signs as the new key before the phone signs as the current one. A board
  recovered from its words takes the same step first: from firmware level 6 it makes the new words
  for its own move, or the phone or a second board holds them.
- **What the list can't see.** An older whole list put back (a backup restored, which the app
  doesn't make: `allowBackup` is off) reads as written. The phone's storage is trusted to keep what
  was synced, and the rename to be atomic.
- **A missing list.** At its first start, before any signature, the phone writes the empty list
  and then a marker file, each synced. The marker without the list can only mean the list went
  missing, and reads as damaged: an empty list is the one state in which the phone signs anything.
  Neither (a fresh app, or one whose data was cleared, which removes both) is an empty list; the
  list without the marker (a stop between the two) reads as the list, and the marker follows. This
  catches a list that went missing on its own, not someone who removes both.
- **What the list holds.** Requests and answers: public keys, owners, operations and signatures,
  nothing secret. But the answers are signed operations: someone with the unlocked phone can show
  them again, including one the member signed and then didn't use, and a computer can hand that in.
  Clearing the app's data, installing it again, or a second phone with the same words starts with
  an empty list, as a second board does.
  - Updating to new words made here: both keys sign.
  - Updating to a key held elsewhere: this phone gives its half only, and says so.
  - Becoming the admin key (an update as the new key, issue #13): another owner's admin key
    becomes these words' key. The phone signs the update to its own key with that key alone; the
    current admin key (in a browser, on a board) signs the same request, and the computer joins
    both halves into the owner's `update` call. The screen shows the owner to compare with the
    computer, the number, and what reset means. It refuses the request for the owner these words
    already are the admin key of.

An owner whose admin key became these words' key isn't the one the words made at first. The phone
doesn't keep which owners that happened for: it signs their later requests as any other, shows
the owner in full with "not the owner these words made at first", and asks to compare the first and
last 8 characters with what was written next to the words when it became the admin key.

The app never keeps the words. The default build stores the admin list in its own storage.
Backups are off. The testnet companion keeps its transaction state separately. Screenshots are blocked, and the
recent-apps screen shows no picture. Leaving the app, "Forget the words", or the end of an update
to new words ends the process, and with it everything it held. A key's seed is zeroed when the key
is dropped.

No network: the manifest removes `INTERNET` and the network-state permissions. The build fails if
the merged manifest asks for any permission beyond the camera (task `check<Variant>Permissions`).
No Google services.

## Layout

- `rust/`: crate `winterlock-admin`, what the app calls through UniFFI. The messages themselves are
  in `core/src/admin.rs` and nowhere else.
- `build-rust.sh`: builds `rust/` for arm64-v8a, armeabi-v7a and x86_64 with the NDK, plus this
  computer's library for the unit tests, and generates the Kotlin bindings into `signer/build/rust`.
  Gradle runs it before each build.
- [`signer/`](signer/) contains Winterlock Signer (Kotlin, CameraX, ZXing and JNA). Its minimum is Android 6 (API 23).
- [`wallet/`](wallet/) reserves space for Winterlock Wallet. It has no Gradle module.
- `rust/fixtures/`: a request (its text, and its QR modules as the test tool draws them), written
  by the Rust tests and read by the Kotlin ones.
- `testtool/`: the computer's side, for testing. A web page over a wasm crate that:
  - makes requests as QR codes;
  - reads the phone's setup code and animated answer: through the camera; from a photo or a
    video made with another device, which the browser decodes; or as pasted text;
  - checks the answer's signatures, and whether it answers the request shown.

  QR codes are made and read in Rust (`qrcode`, `rqrr`), so the page has no JavaScript
  dependencies. Firefox for Android (and Fennec) play a video but give the page blank frames of
  it, through a 2D canvas and through WebGL alike; Chrome on Android reads them.

## Build

You need JDK 17, the Android SDK (platform 35, build-tools 35.0.0), the NDK (27), and Rust with
the targets `aarch64-linux-android`, `armv7-linux-androideabi` and `x86_64-linux-android`.

```sh
cd android
echo "sdk.dir=$HOME/Android/Sdk" > local.properties
./gradlew assembleDebug          # signer/build/outputs/apk/debug/signer-debug.apk
./gradlew testDebugUnitTest      # the bindings on this computer's JVM
./gradlew lintDebug
cargo test -p winterlock-core -p winterlock-admin   # from the repository's root
```

The test tool:

```sh
android/testtool/build.sh       # www/pkg; needs wasm-bindgen-cli 0.2.130
python3 -m http.server --bind 127.0.0.1 8548 --directory android/testtool/www
```

A camera needs a secure context. localhost is one, and an SSH tunnel to it counts as one too. To
try the page without a phone, run
`DEMO_DIR=dir cargo test -p winterlock-admin-tool demo -- --ignored`. It writes what a phone would
show: its setup code, a request, the answer's parts, and the animated answer as a Y4M video, which
Chromium can use as a fake camera (`--use-file-for-fake-video-capture`).

Install on a phone with USB debugging: `adb install signer/build/outputs/apk/debug/signer-debug.apk`.
Then turn the phone's network off for good.

**Release builds** are signed with Winterlock's release key. Android installs an update over the
app only if it carries the same key. Check a downloaded APK before installing it:

```sh
$ANDROID_HOME/build-tools/35.0.0/apksigner verify --print-certs winterlock-signer-admin-<version>.apk
# Signer #1 certificate DN: CN=Winterlock
# Signer #1 certificate SHA-256 digest: c07ef398868293f9ae523225dc2e4d508ac839952a4a01cb46874ec7f0de4a03
```

Use the [offline release procedure](RELEASE.md) to compare two unsigned builds and
sign the approved one. Keep the existing signing identity for updates. Uninstalling
the app erases its signing history and can destroy the companion transaction key.
