# Winterlock in one page

**Each Safe decides whose approvals count. You decide which devices can sign for you.** Your Safe holds the funds. Your Winterlock signer is a separate contract with its own address. You can use that signer in several Safes. Each counts it once toward its approval threshold.

An existing Safe needs its usual approvals to add your signer or replace an old owner address. Once it lists your signer, you can change devices and rotate keys yourself. Each new device makes fresh keys. The Safe keeps its address, funds, owners and threshold throughout those key changes.

## Cryptographic agility

The [signer contract](../contracts/src/safe/AdminOwner.sol) stores a verifier address alongside the admin key and each of the three device keys. A new laptop can use a key with updated signing parameters while another device keeps its existing key and verifier. Neither the signer’s code nor its address needs to change.

| What changes | Who approves it today | What stays the same |
|---|---|---|
| A device joins or leaves | The admin key signs a slot change (`setSlot`). | The signer address and other slots. A new device needs payment keys for each Safe on each network. |
| Control moves to a new admin key | The current and new admin keys both sign `update`. | The signer address. The [move to an offline device](../app/src/screens/admin-move.tsx) keeps paired devices. The contract also supports an explicit reset of all slots. |
| A browser renews its payment keys | The device key certifies a fresh tree (`enroll`) for that Safe and network. | The signer address, device key and WOTS signature algorithm. |

**How a change works.** The admin signature on `setSlot` binds the replacement key and its verifier address together. The other slots keep their verifiers. To change the admin key or its verifier, the current and replacement keys sign the same `update`. Each signature goes through its respective verifier. Apply the operation on each network.

**What a new parameter set needs.** The clients use leanSphincs-f today. A new parameter set needs signing software and a compatible verifier deployed on each network. The [interface](../formal/owner/README.md) takes a 32-byte key, a 32-byte digest and the signature. The [signer proof](../formal/owner-evm/README.md) assumes the verifier answers correctly. The [joined proof](../formal/joint/README.md) discharges that assumption for specific verifier bytecode. A new verifier needs its own evidence.

**Where we’re headed.** Device keys certify payment keys. Individual payments use a separate WOTS check built into the current implementation. Extending agility to this step while preserving the signer address is an open design question. The proxy points to a specific implementation, so deploying a new version alone leaves existing signers unchanged.

We want to prove who can authorize a transition and when retired signatures stop counting. In the [system model](../formal/system/README.md), we want to interrupt a migration between two networks, resume with the original approvals and check that the user can still sign for a personal and a shared Safe.

**What about recovery?** The 12 words recover the corresponding admin key under its original derivation rules. They cannot recreate a device’s random keys or signing history. Changing key derivation or deployment code can produce a different initial signer address from the same words. See the [ERC-8499 recovery examples](erc8499-recovery.md#which-identities-change).

## How it works

```mermaid
flowchart LR
    words["12 words"] --> admin["Admin key<br/>(leanSphincs-f)"]
    admin -- "sets or empties<br/>slots 1 to 3" --> device["Device key, one per device<br/>(leanSphincs-f)"]
    device -- "enrols, per Safe and chain" --> tree["Key tree<br/>one-time keys (WOTS),<br/>two per Safe nonce"]
    tree -- "signs" --> tx["Safe transaction"]
    device -- "signs" --> msg["Message or sign-in"]
    tx --> owner["Owner<br/>one per person"]
    msg --> owner
    owner -- "valid / invalid" --> safe["Safe<br/>counts k of n, unchanged"]
```

- **Each person has an owner contract,** listed in the Safe as that person's owner. When the Safe checks a signature, it asks the owner, which verifies the hash-based signature (EIP-1271).
  - The owner is a 45-byte proxy in front of one shared contract, **AdminOwner** (`contracts/src/safe/AdminOwner.sol`).
  - Identical deployment inputs give the same signer address across networks. Each network has its own state.
- **The admin key** comes from the person’s 12 words. It manages keys and cannot sign a Safe transaction directly.
  - It sets or clears each of three device slots.
  - Both keys approve an admin key change.
  - Admin operations are numbered. One signature can apply across networks, but each network must process the operations in order. [How to catch up a network](production.md#recover-a-network-that-missed-an-admin-operation).
  - It lives on an old Android phone kept offline (QR codes), on the board (USB), or, to try Winterlock, in the browser.
- **A device key** comes from a random seed on the signing device. The admin key authorizes it in a slot. The device key signs two kinds of data.
  - It certifies a tree of one-time keys for each Safe and chain.
  - It signs Safe messages for dapps, including sign-in requests and Permit2 approvals.
  - A slot change invalidates trees and signatures tied to its previous setting across all Safes on that network. Verify the resulting slots on each network before treating a device as retired.
- **One-time keys sign transactions.** The extension's trees have height 10: 1,024 keys for 512 Safe nonces, two per nonce. A key signs for one nonce only, and once that nonce has executed, its key is useless. The extension records each key in its key log before the signature leaves it.
- **Safe's contracts, Transaction Service and app are unchanged.** People propose and confirm through Safe's service; anyone can execute.
- **The relayer** sends the transactions, since a Safe whose owners are all hash-based has no ordinary key to pay gas with. The Safe pays it back through Safe's own gas refund, in USDC or ETH.

## Numbers

Safe v1.4.1, Foundry under Prague pricing, each call its own transaction (`contracts/test/integration/SafeAdminOwner.t.sol`, `test_gas`; Safe v1.5.0 within about 1,300 gas):

| | Gas | Calldata |
|---|---|---|
| ETH transfer from a 1-of-1 Safe, tree height 4 | 149,394 | 2,180 B |
| One owner's transaction signature, at the extension's height 10 | about 71,000; an ECDSA owner's: about 6,000 | 1,832 B; ECDSA: 65 B |
| Each tree level more | about 340 | 24 B |
| A person's owner (the proxy), once per chain | 108,747 | 160 B |
| A device key into a slot (`setSlot`) | 254,862; a slot set again: 218,558 | 4,900 B |
| A device's first tree for a Safe (`enroll`) | 230,430; a later tree: 213,402 | 4,900 B |
| Another admin key (`update`, two signatures) | 396,860 | 9,572 B |
| AdminOwner's code, once per chain for everyone | 675,219 | 2,937 B |

- **A signature's cost in a transaction** comes from the refund's gas table (`app/src/lib/refund-gas.ts`), measured in `contracts/test/integration/SafeRefundGas.t.sol`.
- **Messages** (`contracts/test/integration/SafeAdminOwnerMessages.t.sol`): a device key's signature makes a 4,885-byte entry in Safe's Transaction Service, under its 5,000-byte cap. A dapp's check of it, an `eth_call`, costs 154k gas on Safe v1.5.0 and 174k on v1.4.1. Sign-in with Ethereum and Permit2 accept it; tokens whose permit accepts only ECDSA can't. Details in [notes/safe-messages.md](notes/safe-messages.md).

## Live on Sepolia

The [testnet contracts](../README.md#how-it-works) support a personal Safe or one signer in a shared Safe. The [exposure check](https://winterlock.eth.limo/check/) examines which keys and other permissions can control an account.

- **Choosing a build.** Check the [release notes and artifacts](https://github.com/winterlock-eth/winterlock/releases) for the version you use. For example, [extension v0.3.0](https://github.com/winterlock-eth/winterlock/blob/extension-v0.3.0/app/src/screens/admin-move.tsx) includes moving admin control to fresh words on an offline device.
- **Trying the current source.** The [extension](../app/README.md) can keep the admin key in the browser or use an offline phone or USB board. In the experimental [companion setup](companion.md), the phone also holds the payment keys.
- **Checking readiness.** See the [extension user stories](extension-coverage.md) and [production checklist](production.md) for what has been tested and what remains open.

## Proofs and tests

- **Machine-checked proofs in Lean** connect accepted calls to the signer and verifier specifications under stated assumptions. The [system model](../formal/system/README.md) separately explores user journeys within bounds. See [claims.md](claims.md) for proof scope, test evidence and remaining gaps.
- **Tests** run on Safe v1.4.1 and v1.5.0, including after a freeze that turns off `ecrecover`: transfers, admin operations and messages keep working, since none of the owner's checks calls it.

## Security, briefly

- **Winterlock signers use hash-based signatures.** Other owners and modules can still control a Safe. Check the threshold and all paths that can move funds.
- **One-time keys sign one hash each.** The extension records use before releasing the signature. Copies or rollbacks can lose that history. Never clone a signing profile.
- **A device key has a budget:** the extension stops a device key at 20,000 enrolments and Safe messages, the number leanSphincs-f is rated for (about 31,500, estimated).
- **Whoever controls a browser with a device key can sign with it.** If the browser also holds the admin key, clearing its slot alone leaves the ability to authorize new devices.
- **Strength:** NIST category 1 overall, set by leanSphincs-f's 16-byte hashes. The one-time keys use 24-byte hashes.
- **Not audited.** Testnet only.
- **Found a vulnerability?** Report it privately: see [SECURITY.md](../SECURITY.md).

## Not yet

- **Switching payment algorithms** while retaining the same signer address. See [cryptographic agility](#cryptographic-agility).
- **Messages for team Safes** from the extension: it signs messages for 1-of-1 Safes only.
- **Early renewal.** The [browser renewal flow](../app/src/screens/key-renewal.tsx) waits until the Safe has passed the tree’s nonce range. Replacing it earlier could invalidate pending signatures.
- **Sending without the relayer** ([#11](https://github.com/winterlock-eth/winterlock/issues/11)), and **a post-quantum account for the relayer,** whose own key is ECDSA and would stop working after a freeze ([#38](https://github.com/winterlock-eth/winterlock/issues/38)).
- **AdminOwner's proof on Amsterdam,** an audit, and mainnet.

The earlier owners (owner v2, the combined owner), the Kernel validator, the protocol key owner and the EIP-8141 frame accounts are at the tag [`pre-cleanup-2026-12`](https://github.com/winterlock-eth/winterlock/tree/pre-cleanup-2026-12); [findings.md](findings.md) has their numbers.

## Terms

- **Owner:** a person's proxy in front of AdminOwner, the address listed in the Safe.
- **Admin key:** the leanSphincs-f key from the person's 12 words. It manages the device slots and can replace itself.
- **Admin device:** where the admin key lives: an offline Android phone, the board, or the browser.
- **Device key** (also slot key): a leanSphincs-f key a signing device makes from its own random seed, in one of the owner's three slots. It enrols key trees and signs messages.
- **Setting:** the number of the admin operation that filled a slot. Trees and messages count only while their slot keeps that setting.
- **Key tree:** one-time keys for a range of one Safe's nonces on one chain, enrolled by a device key.
- **Key log:** a signer's record of the keys it has used, written before a signature leaves it.
- **leanSphincs-f:** the stateless, many-time hash-based signature the admin and device keys use: a keccak version of leanSPHINCS from the SPHINCs- project, with 4,660-byte signatures.

## Where next

- [README](../README.md): the files, how to build and test, and the contracts on Sepolia.
- [claims.md](claims.md): what is proved and what is tested, claim by claim.
- [decisions.md](decisions.md): every decision and measurement, in order.
- [findings.md](findings.md): what building the earlier prototypes showed, with the numbers.
- Notes on [messages](notes/safe-messages.md) and [WalletConnect](notes/walletconnect.md).
