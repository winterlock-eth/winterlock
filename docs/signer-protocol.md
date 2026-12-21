# Signer requests and replies

**Proposal, 2026-12-21. Not implemented.** Written against the extension at `2698a7b5`. It replaces the Flat Lab's `WLF1` and `WLF2` codes, which are removed when this lands.

The extension sends the phone one request with the full contents of what it wants signed. The phone rebuilds every digest from those contents, shows them, and signs only after approval. A request never carries a digest, an ABI body or an operation number from the contract.

## Keys

| Key | Where it lives | Signs |
|---|---|---|
| Manager | Derived from the recovery words, typed for each management request. The phone stores only its public key and signing log. | Grants, retirement, verifier changes, rotation, acceptance of a reset |
| Payment key | Random, encrypted on the phone. A separate one for each chain, Safe and row. | Payments, calls and cancellations. For the wallet's own Safe, also messages. |
| Guardian key | Random, encrypted on a phone set up as a guardian only | Its own enrolment and the release of a reset |

Payment keys are reusable leanSPHINCS-f keys. One-time D6 trees can't sign messages and cover a limited range of nonces, so they can't carry the extension's full scope alone. Kind `08` is reserved for them.

After losing the phone, the user enters the words on another device and retires group 1. That revokes every payment key in the group.

## Transport

Requests go to the phone as an animated QR code: `ur:bytes`, 200-byte fragments, the existing fountain code. Replies return the same way or as audio. A request is at most 24,576 bytes and is refused whole if longer. There is one request per approval.

Integers are big-endian. `text` is a `u16` length and UTF-8 bytes. `bytes` is a `u32` length and contents. A decoder must refuse trailing bytes, unknown kinds and nonzero reserved values.

### Setup code, phone to extension

`"WLS1"` · manager public key (32). The extension derives the owner and the Safe from it for any chain. It names no chain and grants nothing.

### Request header

`"WLQ1"` · kind (1) · chain (`u64`) · genesis manager public key (32)

The phone derives the owner address from the genesis key and the pinned deployment. The request doesn't state it.

### Management requests

Each starts with plan (32) · signer stamp (32) · current manager public key (32), and ends with a deadline (`u64`). The signer row is 0, except in kinds `06` and `07`. The phone refuses words that give a different current key.

| Kind | Fields in between | Reply body |
|---|---|---|
| `01` grant | holder (1) · profile (1) · target row (16) · head · retire first (1) · material (32) · scope (20) · rights (1) | material · grant proof · possession proof if the phone holds the key · retirement proof if asked |
| `02` configure | profile (1) · enable (1) | proof |
| `03` rotate manager | head of group 0 · next profile (1) · next material (32) | material · grant proof · possession proof if the phone holds the next key |
| `04` retire group | group (`u64`) · epoch (`u64`) | proof |
| `05` guardian possession | head of group 2 · guardian profile (1) · guardian material (32) | proof |
| `06` release | head of group 2 · next era (`u64`) · next profile (1) · next material (32) | proof |
| `07` accept | as `06` | proof |
| `08` one-time tree | reserved | |

- `head` is digest (32) · epoch (`u64`) · writes (`u64`).
- Profile: `1` leanSPHINCS-f, `2` original leanSPHINCS, `3` D6. The phone pins the identifiers.
- Holder: `0` this phone, `1` the computer, `2` a guardian. Material is zero exactly when the phone will make the key.
- Kinds `06` and `07` sign in the context of the guardian's row, `2 << 64`, whose stamp is the signer stamp. The current manager field holds the key that signs: the guardian for `06`, the successor for `07`.

The phone accepts these grants only:

| Row | Rights | Scope |
|---|---|---|
| `1 << 64` | payments and messages (24) | the wallet's own Safe |
| `(1 << 64) + 2` and up | payments (8) | one shared Safe |
| `2 << 64` | recovery (32) | none |

With "retire first", the target is row `1 << 64` and `head` is group 1's head before retirement. The retirement names its epoch, and the grant names the empty head of the next epoch.

### Votes

Each starts with plan (32) · row (16) · stamp (32) · Safe (20) · site (`text`, empty if none).

| Kind | Rest | Reply body |
|---|---|---|
| `10` transaction | the ten SafeTx fields in the core's encoding, `bytes` | proof |
| `11` personal message | the message, `bytes`, at most 2,000 | proof |
| `12` typed data | JSON with `domain`, `types`, `primaryType` and `message`, `bytes` | proof |

Large integers in typed data are decimal strings. The extension sends the JSON it hashed, not the site's original text.

### Reply

`"WLA1"` · kind (1) · keccak256 of the request (32) · body. The extension checks that the hash matches its request and verifies every proof against its own digest before using it.

## What the phone knows

**Recomputed or fixed on the phone:** the owner, SafeTx and message hashes, every statement digest, profile identifiers, the token list for each supported chain, and the binding of each payment key to its chain, Safe, row and registration. A vote must match the stored binding exactly.

**Claimed by the computer:** plan, stamps, heads and epochs, whether something is on chain yet, the Safe nonce, balances, and the site name. A false plan, stamp, head or epoch gives a signature the contract rejects. The phone labels the site name as the computer's claim. It shows no balances, no balance changes and no names from the computer.

For a shared Safe, the phone says that this is one approval and that it can't see the other signers or the threshold.

## Rules for transactions

- Only plain calls. Delegatecalls and batches are refused until the extension supports them with its own checks.
- A call to the Safe itself passes only as a cancellation. A call to the owner or the zero address is refused.
- `transfer(address,uint256)` to a token on the phone's list shows the token and amount. Any other calldata is shown as a contract call, with target, value, selector and full data, and needs a second approval.
- The refund is always shown with its receiver and highest expected amount. The refund token must be ETH or a listed token.
- Changes to Safe owners, the threshold, modules, guards and the fallback handler are calls to the Safe, so they are refused.

## Rules for messages

- Only a payment key with message rights signs them, so never one for a shared Safe.
- Personal messages must be nonempty. A message of exactly 32 bytes is refused. Bytes that aren't readable text are shown as hex.
- Typed data must be for the request's chain if it names one. `SafeTx`, `SafeMessage` and `SafeOp` are refused, as is a `verifyingContract` that is the Safe, the owner or another account the phone knows.

## Deadlines and retries

The request names the deadline: the latest block's time plus 3,600 seconds. The phone refuses one that has passed by its own clock, or that is more than 4,200 seconds ahead, and asks the user to check the clock. One rule covers all management requests, because a guardian's possession and the manager's grant must name the same deadline.

Signing is deterministic, so the same request gives the same bytes. Before signing, the phone writes each digest to that key's log and reads it back. Each reusable key has a budget of 20,000 digests.

For a key it makes, the phone stores the key before replying and finds it again by chain, owner, row, scope and head. An extension that lost the reply can ask again, with a new deadline, and gets the same key.

One phone holds many payment keys, and the extension may ask for a new one at any time. The words are needed only for management requests.

## Vectors

`core/tests/vectors/signer_requests.json` holds one accepted request and reply for each kind, plus refused ones. The Rust parser and the extension's encoder both run against it.
