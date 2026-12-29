# Winterlock in one page

**Each Safe decides whose approvals count. You decide which devices can sign for you.** Your Safe holds the funds. Your Winterlock signer is a separate contract with its own address. You can use that signer in several Safes. Each counts it once toward its approval threshold.

An existing Safe needs its usual approvals to add your signer or replace an old owner address. **The Safe must be version 1.4.1 or later.** An older one, such as 1.3.0, accepts the new owner and can then no longer count its vote, so a Safe that depends on that vote is locked for good. Update the Safe first. Once it lists your signer, you can change devices and rotate keys yourself. Each new device makes fresh keys. The Safe keeps its address, funds, owners and threshold throughout those key changes.

The [browser wallet](../app/README.md) can keep both keys in the browser. With the [Android companion](companion.md), the manager stays on your phone. You choose whether the phone or the browser signs payments. Each network keeps its own record of which keys are active. See [release availability](production.md) for each build.

## How it works

The Safe calls a [FlatMember proxy](../contracts/src/flat/FlatMember.sol). Its 45-byte runtime delegates to a shared [FlatSafeOwner implementation](../contracts/src/flat/FlatSafeOwner.sol) while the member keeps its own credentials and profile registrations.

A credential carries rights, a group and an account scope. Its position in the table gives it no special authority. The [permission table](../formal/flat-owner/FREEZE.md#what-a-credential-may-do) lists the exact combinations.

| Goal | Authority |
| --- | --- |
| Add a device or retire a compromised group | A manager has MANAGE. Every change must leave an active manager. |
| Replace a key without changing its rights | ROTATE permits replacement within the row with successor acceptance. |
| Make a payment | TX permits transaction approvals in scope. A reusable key with TX and ISSUE can register a scoped transaction tree. |
| Sign a message | A reusable key needs MESSAGE. A WOTS tree can never authorize a message. |
| Recover control | An optional RECOVER credential can release a reset with the successor’s acceptance. It cannot manage devices. |

Removing a single device row leaves its sibling trees active. Retire the entire group to revoke them together. A [Safe transaction guard](../formal/flat-owner/SOLIDITY.md#optional-transaction-guard) can apply additional requirements to the transaction path it covers.

## Cryptographic agility

A verifier profile specifies how to check a key and proof. To change the signing scheme with a single manager, that manager first admits the successor profile, then rotates its own key with the successor’s consent. The successor retires the old profile. Retirement permanently rules out that profile for the member.

The [migration proof](../formal/flat-owner/implementation/migration/README.md) follows all three calls through the member proxy under explicit signature, code, storage and gas assumptions. The [rehearsal](../contracts/FLAT-DEPLOYMENT.md#rehearse-deployment-and-migration) exercises the change with test keys and checks that the same Safe can still pay. Check actual control of the successor key before retiring the previous profile.

Equal creation inputs can give the same address on multiple networks. Authorizations and state are chain-specific. [Check each network separately](production.md#recover-a-network-that-missed-a-change) after a partial change.

## Signing and recovery

A WOTS tree is restricted to one account and a nonce range. The Safe’s nonce protects execution. It cannot reveal every signature that a device already disclosed, for example to an RPC during simulation.

Use one writer. Commit the leaf reservation to durable storage and read it back before disclosing the signature. A copied profile or restored backup can miss a prior disclosure even with an honest RPC. Never restore one-time keys. After a loss of history, retire the affected group on every chain and enroll fresh keys and trees. See the [signing assumptions](../formal/flat-owner/SIGNING.md).

## Evidence

Use the [verification record](flat-release-evidence.md) to distinguish Lean results, fixture tests and assumptions. [Release tracking](https://github.com/winterlock-eth/winterlock/issues/168) covers outstanding work on the candidate. For security reports, use [private disclosure](../SECURITY.md).
