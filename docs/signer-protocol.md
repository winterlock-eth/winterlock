# Signer requests and replies

**Agreed on 2026-12-21.** The guardian's setup code and the rules for who signs kinds `03` and `05` to `07` were added on 2026-12-25, and key type `4` for payment keys on 2026-12-26, with the grant that also allows its key's type. Kind `09` and holder `3`, for a device without the wallet's words, were added on 2026-12-27. Several paying devices for one wallet, and kind `0a` that removes one, were added on 2026-12-28. The payment key of the recovery words (holder `4`, flag `4` and the rest of kind `03`) was added on 2026-12-29, together with the member contract that [D18](decisions.md) describes. The parser is `request/`, a crate that every signing device uses. The app uses it on the branch `signer-full`. Written against the extension at `2698a7b5`. It replaces the Flat Lab's `WLF1` and `WLF2` codes, which are removed when this lands.

The extension sends the phone one request with the full contents of what it wants signed. The phone rebuilds every digest from those contents, shows them, and signs only after approval. A request never carries a digest, an ABI body or an operation number from the contract.

## Keys

| Key | Where it lives | Signs |
|---|---|---|
| Manager | Derived from the recovery words, typed for each management request, with two exceptions. Straight after setup, while the app stays open, the grant of the phone's own payment key (kind `01`, holder `0`, a row for the wallet's own Safe), with or without the words' own key (flag `4`), is signed with the key of the words just entered. The other is a change of words, see [Keys that stay during a change of words](#keys-that-stay-during-a-change-of-words). The phone stores only its public key and signing log, one of each for every set of words the wallet has had. | Grants, retirement, verifier changes, rotation, acceptance of a reset |
| Words' payment key | Derived from the recovery words like the manager. It is the words' `default` key by ERC-8499, a leanSPHINCS:160-v1 key. The phone stores only its signing log. | Its own possession. The phone never pays with it. |
| Payment key | Random, encrypted on the phone. A separate one for each chain, Safe, row and key type. | Payments, calls and cancellations. For the wallet's own Safe, also messages. |
| Guardian key | Random leanSPHINCS-f key, encrypted on a phone set up as a guardian only. That phone holds no wallet and has no words. | Its own enrolment and the release of a reset |

Payment keys are reusable keys of the type their grant names: leanSPHINCS-f (`1`) or leanSPHINCS:160-v1 (`4`, experimental: its verifier is tested and not proved, and upstream is under audit). The manager, a successor and a guardian keep type `1`. One-time D6 trees can't sign messages and cover a limited range of nonces, so they can't carry the extension's full scope alone. Kind `08` is reserved for them.

| Key type | Material (32) | Proof |
|---|---|---|
| `1` leanSPHINCS-f | the public key | the signature, 4,660 bytes |
| `4` leanSPHINCS:160-v1 | Keccak-256 of the 40-byte public key | the public key and the signature, 6,812 bytes |

A member allows types `1` and `4` from its creation. A recovery begins a new era, and in it the member allows only its new manager's type. Until type `4` is allowed there again, the network refuses a grant of a key of that type. The phone can't see whether it is allowed. The extension can: where it isn't, its kind `01` sets the flag that also allows the type, and the reply ends with the permission. Kind `02` allows a type by itself. A type that was turned off stays off.

After losing the phone, the user enters the words on another device and retires group 1. That ends every payment key in the group, including the ones for shared Safes, but only on that network. It must be repeated on each network.

## The recovery words' own payment key

The words make two keys, both by ERC-8499 with account 0 and key 0 (`core/src/slip28.rs`): the manager, under the account type `winterlock.eth/safe-v1`, and the ERC's `default` key. The second is registered at row `3 << 64`, for payments (8) of the wallet's own Safe only, with type `4`. Another wallet that follows the ERC derives it from the same words, finds the member by the contract's `SignerAdded` event, and can pay from the Safe or give it another signer. It gives nobody new power: whoever has the words can grant any payment key.

It belongs to no device. Removing a device, or all of them (kind `04`, group 1), leaves it.

**It has to change with the words.** It is in group 3 and the manager in group 0, so a change of the manager alone leaves the old words able to pay. So kind `03` always replaces both. The extension sends both edits in one transaction, the manager's first. The next manager signs the second, under the stamp that the first gives it. Anyone can send a signed edit, and the first alone ends every proof by the old manager. A proof by the next one can still be sent until the deadline. After a change of words, the extension reads the row on each network, and asks for holder `4` where it is empty or holds an older key. A recovery empties the row.

## Paying devices

A wallet can have up to 16 devices that pay, each alone and each with its own keys. Every device has a block of rows in group 1. For device `i`, from 0 to 15, the block starts at `(1 << 64) + (i << 32)`:

| Row in the block | Key |
|---|---|
| 0 | the device's key for the wallet's own Safe |
| 1 | the device's one-time tree, reserved |
| 2 to 31 | the device's keys for shared Safes, one each |

No other row in group 1 holds a payment key. A device has a separate key for each Safe, and only the block shows on chain that they belong together. The number of a device doesn't say what kind of device it is.

- **Adding a device** retires nothing. The extension reads the chain and takes the first block whose 32 rows are all empty. For a shared Safe it takes the first empty row in the device's block.
- **Removing a device** (kind `0a`) ends every key in its block, and the others can still pay. If only its key for the own Safe were removed, the device could still approve payments of shared Safes.
- **Removing all devices** is kind `04` for group 1. It binds only the group and its epoch, so it doesn't matter what the computer says about the keys. It is the right choice for a stolen device if the computer isn't trusted.
- **Each network has its own rows.** A device is added and removed once per network, and the screens name the network.
- **A recovery removes all devices**, because it begins a new era.
- **Every write to group 1 moves its head.** A grant or removal that lands in between makes a signed reply useless, and the extension asks again with the new head.

The phone accepts Sepolia, Arbitrum Sepolia and Base Sepolia. A lab build also accepts local chains. Listing a token for a chain doesn't enable the chain.

## Transport

Requests go to the phone as an animated QR code: `ur:bytes`, 200-byte fragments, the existing fountain code. The code carries the message as one CBOR byte string with the shortest header, and a reader refuses anything else. Replies return the same way, which needs a camera reader in the extension. Audio stays for single proofs: a replacement grant is about 14 KB, 16 KB for a key of type `4`, or 23 KB with the words' own key, too long to play. A request is at most 24,576 bytes and is refused whole if longer. Both sides read this limit from the vectors file. There is one request per approval.

Integers are big-endian. `text` is a `u16` length and UTF-8 bytes. `bytes` is a `u32` length and contents. A decoder must refuse trailing bytes, unknown kinds and nonzero reserved values.

### Setup code, phone to extension

`"WLS1"` · the wallet's first manager public key (32). The extension derives the owner and the Safe from it for any chain. It names no chain and grants nothing. On a new phone this key is also the current manager. After a change of words or a reset it isn't, and the extension reads the current manager from row 0 on each chain.

`"WLG1"` · guardian public key (32), from a guardian's phone. The key's profile is `1`. It is the material of the guardian's grant (kind `01`, holder `2`) and of kinds `05` and `06`.

### Request header

`"WLQ1"` · kind (1) · chain (`u64`) · genesis manager public key (32)

The phone derives the owner address from the genesis key and the pinned deployment. The request doesn't state it.

### Management requests

Each starts with plan (32) · signer stamp (32) · signer profile (1) · signer public key (32), and ends with a deadline (`u64`). The signer row is 0, except in kinds `06` and `07`. The signer is the current manager, except in kind `06` (the guardian) and kind `07` (the successor). It signs every proof except a possession proof, which the key being enrolled signs. The phone refuses to sign with any other key.

| Kind | Fields in between | Reply body |
|---|---|---|
| `01` grant | holder (1) · profile (1) · target row (16) · head · flags (1) · material (32) · scope (20) · rights (1) · with flag `4`, head of group 3 | material · grant proof · possession proof if the phone makes the key · retirement proof if asked · configure proof if asked · with flag `4`, words' key |
| `02` configure | profile (1) · enable (1) | proof |
| `03` rotate manager | head of group 0 · next profile (1) · head of group 3 · own Safe (20) | material · grant proof · possession proof · words' key |
| `04` retire group | group (`u64`) · epoch (`u64`) | proof |
| `05` guardian possession | head of group 2 · guardian profile (1) · guardian material (32) | proof |
| `06` release | head of group 2 · next era (`u64`) · next profile (1) · next material (32) | proof |
| `07` accept | as `06` | proof |
| `08` one-time tree | reserved | |
| `09` payment key without the words | profile (1) · target row (16) · head · scope (20) · rights (1) | material · possession proof |
| `0a` remove keys of one device | head of group 1 · count (1) · count × (row (16) · material (32)) | a proof for each row, in order |

- `head` is digest (32) · epoch (`u64`) · writes (`u64`).
- `words' key` is the material of the words' own payment key (32), the manager's grant proof for it at row `3 << 64` (4,660) and its possession proof (6,812). In kind `03` they are the new words' key and the next manager's grant.
- Profile: `1` leanSPHINCS-f, `2` original leanSPHINCS, `3` D6, `4` leanSPHINCS:160-v1. The phone pins the identifiers, so a changed verifier needs a new number and a new app. The signer of a request, the next manager (`03`), a guardian (`01` with holder `2`, `05`) and a successor (`06`, `07`) can't have type `3` or `4`. A payment key (`01` with holder `0`, `1` or `3`, and `09`) has type `1` or `4`, and the words' own has type `4`.
- A proof's size follows from the type of the key that signs it. In a grant of type `4` to the phone, the grant, retirement and configure proofs are the manager's (4,660 bytes each) and the possession proof is the new key's (6,812 bytes). The largest reply has 23,045 bytes: a new key of type `4` on the phone, with the words' key. A change of words has 20,893.
- Flags in kind `01`: `1` is "retire first", `2` is "allow the type first", `3` is both, and `4` is "register the words' own payment key too". The phone refuses any other value. `4` is never set with another flag, because the reply would be longer than the 24,576 bytes that a code carries. It goes only with a key for the wallet's own Safe, at the row of any device. The phone's own key and the words' key then need one approval.
- Kind `09` is for a device that doesn't have the wallet's words, such as the board. See [A device without the words](#a-device-without-the-words).
- Kind `0a` names 1 to 4 rows of one device's block, in rising order, so the key for the own Safe goes first. More rows take another request. Each proof is the manager's, for an edit to an all-zero key. The first is on the head in the request, and each later one on the head that the one before it leaves, which the phone computes. They must land in that order, best in one transaction.
  - The proofs bind the rows and the head, not the keys. The material is what the computer says is there, and the phone says so. It shows each key's check code, says if one is its own, and refuses its own key at another row.
- Kind `05`: the header names the current manager, because the possession is signed in the manager's context. The guardian's key, the material in the request, makes the only proof. The phone refuses if it doesn't hold that key.
- Holder: `0` this phone, `1` the computer, `2` a guardian, `3` another signing device, `4` the recovery words. Material is zero exactly when the phone makes the key, which is for `0` and `4`.
- Holder `4` registers the words' own payment key by itself, with flags `0` or `2`. Its reply is the words' key, then the configure proof if asked.
- Kind `03`: the phone makes the next manager's words during the approval and checks the user's written copy before it signs. It stores the next public key first. A retry needs both sets of words. The next profile must be `1`.
  - The signer is whichever of the wallet's manager keys the request names. If that is the newest, the phone makes new words, or takes ones that the user already has from a change that another phone began. If it is an older one, as on a network that hasn't changed yet or in a retry, the phone signs the change to the newest key it has, so every network ends on the same words.
  - A phone that was set up again during a change may not know the signer. It then takes the signer for an older set, learns its key, and signs the change to its own newest one. It can't check this, so it warns, unless the signer is the wallet's first key, which is always older. The warning names the network and both keys by their first and last four bytes, for the user to compare with the extension. A phone set up with the wallet's first words refuses instead: there the signer can only be newer. The extension should refuse a reply whose next key was already replaced on any network.
  - If the user has lost the new words before every network changed, the phone can make others. They take the place of the lost ones on every network that hasn't changed. A network that has can only be changed with the lost words.
  - The old words end on a network only when both edits have landed. The phone can't see that, so the extension says when a network, and when every network, is done. A change covers every network, also one where the member doesn't exist yet. There the same request goes with the member's creation, in the context of the first manager's key. Otherwise the old words would keep the wallet's address on it. For the same reason a network that is added later needs the wallet's first words, so nobody should be told to destroy them.
- Kinds `05` and `06` are signed only by a guardian's phone, and it signs nothing else. It guards one wallet: the first whose enrolment it signs. It warns before a second release, on the same chain and era, to a different key.
- Kind `07`: the successor's words are made on a phone beforehand, and its setup code supplies the next material in `06` and `07`.
- A phone that has signed nothing yet takes over the wallet that its first management request names, if the request's signer is the phone's own key. This is how a successor's phone becomes the wallet's phone in kind `07`, and how a new phone is restored from words that replaced the wallet's first ones. The phone says so and asks twice. A phone already in use refuses a request for another wallet.
- Kinds `06` and `07` sign in the context of the guardian's row, `2 << 64`, whose stamp is the signer stamp.

The phone accepts these grants only:

| Row | Rights | Scope |
|---|---|---|
| row 0 of a device's block | payments and messages (24) | the wallet's own Safe |
| rows 2 to 31 of a device's block | payments (8) | one shared Safe |
| `2 << 64` | recovery (32) | none |
| `3 << 64`, only the words' own key | payments (8) | the wallet's own Safe |

"Retire first" ends the keys of every device, so only a grant to row `1 << 64` may ask for it, never one that adds a device. With it, `head` is group 1's head before retirement. The retirement names its epoch, and the grant names the empty head of the next epoch. If only the retirement landed, the extension asks again without "retire first" and with that empty head.

With "allow the type first", the manager also signs what kind `02` signs to enable the grant's profile, under the grant's deadline, and that proof comes last in the reply. So one request and one approval pair a payment key of type `4` with a wallet that doesn't allow the type on that network, as after a recovery. The extension sets the flag where the member doesn't allow the type. The proof is sent to the chain only if that is still so, because the contract refuses to enable a type twice. The phone refuses the flag for the type of the manager's own key, which is always allowed, and for a guardian. It finds its key again by the same place with or without the flag.

The phone refuses to retire group 0 or to disable the current manager's profile. Disabling a profile is permanent, and the phone says so. A grant to the computer (holder `1`) gets its own warning, because it lets the computer pay without the phone. The phone also shows the key's check code, to compare with the computer that will pay: a false computer could ask for a key that isn't the new device's.

### Keys that stay during a change of words

A change of words needs the old and the new words, on every network. So that nobody types both sets for each network, the phone keeps the two manager keys after the first approval, in memory only. They approve nothing but the same change on another network: kind `03`, signed by the old key, to the same new key. The user still reviews and approves each network.

The phone wipes both keys at the first of these:

- the change is approved on the last of the wallet's networks. A request names one network, so the phone counts the three that it knows
- the app is left, or the phone is locked. This ends the whole app
- ten minutes after the first approval. Later approvals don't extend this

After that it asks for both sets of words again. The new words are always confirmed from the written copy before anything is signed, so before the first network.

### A device without the words

A board holds payment keys and no recovery words, so it can't grant its own key. Pairing it takes two requests with the same deadline, plan, stamp, head, row, scope, rights and profile:

1. Kind `09` to the device. It makes a key for that place, stores it, shows its check code and answers with the material and the possession proof.
2. Kind `01` with holder `3` and that material to whoever has the words. The reply has the grant proof, and the retirement and configure proofs if asked. On a phone, the person compares the key's check code with the one on the device's screen.

The chain needs both proofs. A possession proof alone gives nobody anything, and it counts only with a grant for the same deadline.

- The head in kind `09` is the one the grant writes on. After a retirement, that is the empty head of the next epoch.
- The rows, scopes, rights and profiles are those of a grant. The device finds its key again by the same place, so a repeated request with a new deadline gives the same key.
- The check code is eight words of the BIP-39 English list, from a hash of the material (`check_code` in `core/src/leansphincs160.rs`, vectors in `core/tests/vectors/key_check_code.json`). It isn't secret and isn't a recovery phrase.
- The computer says who holds a key, and nothing on chain records it. So holder `3` warns as strongly as holder `1`, and only the comparison shows that the key is the device's.
- The comparison doesn't show whose device it is. Someone who pretends to help can read out matching words for their own device. So for holders `1` and `3`, the device with the words first warns to approve only for the person's own device, with its screen in front of them.
- A phone refuses kind `09`. If it has the words, kind `01` with holder `0` does the same in one request.

Such a device may do less than a phone:

- Without a clock it can't check a deadline. It signs votes, which have none, and kind `09`. For kind `09` it shows the deadline as a date and doesn't check it. The device with the words does check it, when it signs the grant. Every other management request is refused.
- It may refuse any request over 16,384 bytes. The extension sends it none.
- It may refuse kind `12`, if its screen can't show typed data in full.
- It may show the calldata of a call it doesn't know as a hash and a length. A phone shows every byte.
- It may keep no list of the nonces it approved. Then it doesn't warn about a second payment at the same nonce, as a phone does.

The pairing doesn't show how well a device protects its key.

### Votes

Each starts with plan (32) · row (16) · stamp (32) · Safe (20) · site (`text`, at most 200 bytes, empty if none).

The proof is raw. The extension builds the Safe's signature around it from the row, the leaf selector, the Safe and the contents.

| Kind | Rest | Reply body |
|---|---|---|
| `10` transaction | the ten SafeTx fields in the core's encoding, `bytes` | proof |
| `11` personal message | the message, `bytes`, at most 2,000 | proof |
| `12` typed data | JSON with `domain`, `types`, `primaryType` and `message`, `bytes` | proof |

An approval has no deadline. A payment that the computer reports as failed can still go through until its nonce is used. If the person approves it again at the next nonce, both can be paid. Two approvals at the same nonce can't. A signing device can't see the chain, so it can't tell. It shows the nonce with the payment.

For a wallet's own payments, the extension guards against this. A retry sends the same signed bytes. While a payment is open, the only other approval that the extension asks for at its nonce is a cancellation. It asks for a payment at the next nonce only once the earlier one is on chain. These rules cover the payments of one device, and it doesn't know what another device has waiting. At the same nonce only one of the two can go through. A false computer can skip these rules.

The phone hashes a message first, as EIP-191 or EIP-712 defines. That 32-byte hash is the content of the `SafeMessage` it signs.

Typed data must list `EIP712Domain` in `types`. Large integers are decimal strings. The extension normalises the site's JSON, hashes the normalised form and sends exactly that. It also hashes the site's original and refuses the request if the two differ.

### Reply

`"WLA1"` · kind (1) · keccak256 of the request (32) · body. The extension checks that the hash matches its request and verifies every proof against its own digest before using it.

## What the phone knows

**Recomputed or fixed on the phone:** the owner, the wallet's own Safe, SafeTx and message hashes, every statement digest, profile identifiers, the token list for each supported chain, and the binding of each payment key to its chain, Safe, row and registration. A vote must match the stored binding exactly.

**Claimed by the computer:** plan, stamps, heads and epochs, whether something is on chain yet, the Safe nonce, balances, and the site name. A signature over a false plan, stamp, head or epoch is rejected while the claim is false, but could count if the chain later reaches that state. Management signatures end with their deadline. Votes have none, and a vote for a future nonce stays usable. So the phone always shows the nonce, and warns if it has already approved a different transaction for the same chain, Safe and nonce.

The phone labels the site name as the computer's claim. It shows no balances, no balance changes and no names from the computer.

**Checked only by the computer:** whether a target is the Safe's guard, a module or its fallback handler, warning lists, and whether an address has code.

For a shared Safe, the phone says that this is one approval and that it can't see the other signers or the threshold.

## Rules for transactions

- Only plain calls. Delegatecalls and batches are refused until the extension supports them with its own checks.
- A call to the Safe itself passes only as a cancellation. A call to the owner or the zero address is refused, and so is a call with neither value nor data.
- A token transfer of 0 is refused, and so is one to the zero address, the Safe, the owner or the token.
- `transfer(address,uint256)` to a token on the phone's list shows the token and amount. Any other calldata is shown as a contract call, with target, value, selector and full data, and needs a second approval.
- The refund is always shown with its receiver and highest expected amount. The refund is in ETH with a gas price of 1, or there is none. One without a receiver is refused, because the Safe would pay whoever submits. This also applies to a shared Safe's proposal made elsewhere, so the extension explains the refusal before it shows a code.
- Changes to Safe owners, the threshold, modules, guards and the fallback handler are calls to the Safe, so they are refused.

## Rules for messages

- Only a payment key with message rights signs them, so never one for a shared Safe.
- Personal messages must be nonempty and at most 2,000 bytes. A message of exactly 32 bytes is refused. Bytes that aren't readable text are shown as hex.
- The typed data's domain must have exactly one `chainId`, of type `uint256`, equal to the request's chain. Its message may take at most 8,000 characters as `JSON.stringify(message, null, 2).length` counts them.
- A typed value may sit inside at most 32 arrays and structs, not counting the message itself. `uint8` with 32 pairs of brackets passes, and with 33 it is refused.
- The phone shows one line for each value and for each empty array. All lines of the message together may take at most 16,000 bytes, and so may all lines of the domain. A line counts the UTF-8 bytes of its path, its type as written in `types`, and its value:
  - The path joins names with `.` and indexes with `[n]` from 0: `others[1].wallet`. It leaves out the message itself.
  - A string counts its own bytes, without quotes or escapes. `bytes`, `bytesN` and `address` count as hex with `0x`, integers as decimal digits with any minus sign, `bool` as `true` or `false`, and an empty array as 2.
- `SafeTx`, `SafeMessage`, `SafeOp` and `EIP712Domain` are refused as primary types, as is a `verifyingContract` that is the Safe, the owner or another account the phone knows.

## Deadlines and retries

The request names the deadline: the latest block's time plus 3,600 seconds. The phone refuses one that has passed by its own clock, or that is more than 4,200 seconds ahead, and asks the user to check the clock. One rule covers all management requests, because a guardian's possession and the manager's grant must name the same deadline.

Signing is deterministic, so the same request gives the same bytes. Before signing, the phone writes each digest to that key's log and reads it back. A key of type `1` has a budget of 20,000 digests. A key of type `4` has 65,343: half of the 130,687 its type allows, so that one complete loss of the count stays inside it. Such a key signs one digest for each request, through the core's budget guard (`leansphincs160_budget`).

For a key it makes, the phone stores the key before replying and finds it again by chain, owner, plan, signer stamp, row, scope, rights, key type and the head the grant writes on. That is the head after retirement, so a repeated request finds the same key whether or not the retirement landed. An extension that lost the reply can ask again, with a new deadline, and gets the same key.

One phone holds many payment keys, and the extension may ask for a new one at any time. The words are needed only for management requests.

## Tokens

One JSON file lists the tokens of each chain. Both sides test against it.

## Vectors

`android/rust/fixtures/signer_requests.json` holds accepted requests of each kind with their digests, refused requests with the reason, and the typed-data limits exactly at and one over. It holds no replies. The Rust parser and the extension's encoder both run against it. Each statement names who signs it: the request's signer, the key made for the request, or the words' own payment key. `android/rust/tests/wallet.rs` makes replies and verifies the proofs of grants, payments, personal messages, a change of words, the words' own payment key, a guardian's enrolment and release, and a successor's acceptance, for payment keys of both types.
