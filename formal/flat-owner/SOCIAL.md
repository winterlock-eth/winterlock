# Optional social recovery

The [flat owner](../../contracts/src/flat/FlatOwner.sol) supports recovery after key loss. Users who want it enroll a separate RECOVER credential before losing access. Everyone else can omit it. Guardian thresholds belong to the verifier. Spending restrictions belong to the relying account.

**Trust boundary.** A dishonest quorum can take over the identity immediately. An unrestricted manager can remove the quorum immediately. The owner has no timer or veto. Keep management credentials separate from everyday devices. The [removal notice experiment](#protecting-a-route-against-a-hostile-manager) remains outside the candidate.

## Ethereum practice, December 2026

[Ethereum.org's wallet criteria](https://ethereum.org/contributing/adding-wallets/) describe social recovery as help from guardians after key loss. [Draft ERC-7093](https://eips.ethereum.org/EIPS/eip-7093) leaves the timing of recovery to policy. The examples below show two distinct reasons to delay an operation.

| What must wait? | Who gets time to act? | Examples |
|---|---|---|
| Guardians replacing the signer | Existing signers can stop a dishonest recovery if they notice it and still have enough keys. | [Safe RecoveryHub](https://help.safe.global/articles/9622260218-account-recovery-with-saferecoveryhub) defaults to 28 days. [Candide](https://docs.candide.dev/wallet/plugins/how-to-add-a-guardian/) defaults to three days. |
| A manager removing guardians | Guardians can respond to a stolen management key. | [Argent](https://github.com/argentlabs/argent-contracts/blob/develop/contracts/modules/SecurityManager.sol) has a separate period for guardian changes. [Candide](https://github.com/candidelabs/candide-contracts/blob/main/contracts/modules/social_recovery/storage/GuardianStorage.sol#L69-L93) lets the Safe remove guardians immediately. Our notice experiment delays removal. |

The first delay looks feasible as an optional recovery profile. A separate contract would record a quorum-approved request for the exact reset digest and handle cancellation. The [read-only verifier](../../contracts/src/flat/Profiles.sol) could check that the request has matured and remains live. This design still needs tests and proofs, including cancellation on each chain. Giving a manager an unconditional veto also lets a stolen manager key block legitimate recovery.

The second delay would constrain every management path. We found no common requirement for it in the designs surveyed. Users concerned about theft of a single key could require multiple independent approvals for every MANAGE credential from setup. Compromise of the full management threshold would still let an attacker disable recovery.

Recovering one Safe can replace a lost owner in that Safe. Recovering the Winterlock identity preserves its address across relying accounts on the recovered chain. Neither action reverses transfers already executed.

## One credential representing three guardians

The [test verifier](../../contracts/test/flat/Quorum.sol) checks two distinct leanSPHINCS-f keys out of a committed list of three. It understands signatures over a digest and has no knowledge of owner operations. The owner sees a single credential. The threshold is independent of every Safe's own threshold. The test uses public fixture keys and assumes three independent people in a real deployment. Its enrollment proof reveals all three public keys, even though the row stores only their commitment.

In the candidate, bit 32 is exclusive, global and reusable. The owner rejects combinations with other rights, account scope or a tree. The recovery row cannot vote, grant a credential, manage verifiers, retire groups, rotate itself or serve as the surviving manager. It can release a reset. Normal managers can still reset.

1. Before losing access, admit the quorum profile, enroll the set with its possession proof in an independent group and keep a usable successor algorithm admitted. Do this on each network.
2. On loss, the user supplies a fresh key. The guardians authenticate the person and review the exact local plan. Two authorize the release. The new key separately accepts the same plan. No old personal key is needed.
3. The same owner address now has only the successor manager. Previous credentials and the guardian grant disappear. Re-enroll guardians and devices, and create fresh WOTS instances. Even on chains with matching addresses, deliver separate approvals. A history-sensitive Safe must accept the path including the quorum's release and the new profile's acceptance.

**A quorum is an ultimate control authority.** A colluding quorum can choose a key it controls and supply its acceptance. The permission reduces the operations directly available to that row. It does not prevent takeover by a dishonest quorum. The experiment also assumes the user does not install an additional unrestricted manager for the same guardians.

A recovery credential cannot satisfy the last-manager check. An earlier experiment gave guardians MANAGE and restricted their verifier to resets. That could leave them as the only manager even after retirement of their only successor profile. It cannot certify possession or the semantics of arbitrary adapters using MANAGE. Loss recovery still depends on a live quorum and an available, admitted successor profile.

## Protecting a route against a hostile manager

Protecting just the row misses group retirement, sibling edits that invalidate the signed group head, retirement of either required verifier and a competing reset. The [experimental patch](social/notice.patch) protects one route at a time. Its notice period concerns **removing the guardians**. The guardians can recover immediately. This differs from [delayed recovery to a fixed successor](DESIGN.md#recovery-choice).

* A manager explicitly binds one RECOVER row, its stamp and an admitted successor profile. The guardian group must have only its initial write in the current epoch. Protection starts when this transaction commits. The protocol cannot guarantee a setup transaction beats a competing operation.
* While protected, the entire group and both profile admissions are preserved. Other reset authorities, including managers and newly installed recovery groups, cannot reset. Only the protected quorum can release to the designated profile. The destination key is chosen at recovery time.
* A manager can request removal. The experiment uses seven days from inclusion for notice and one day for completion. These are illustrative parameters. A second manager authorization, possibly from the same manager, binds the deadline and is accepted only during the completion window. An expired request requires a new wait. Completion deletes the guardian row. A successful guardian reset clears the pending removal. Replacing the set requires a fresh installation and protection, ideally batched to avoid a gap.
* The window gives guardians time to recover if they are monitoring and can obtain inclusion. They have no separate veto. During the completion window either valid transaction can win. The manager can still grant spending rights, and another chain's clock may be different. The interval is measured from the request, never from the time of compromise.

This trades immediate cryptographic retirement for protection of a previously selected profile. After migrating an ordinary manager to a different profile, the protected variant still blocked a ban of the designated successor profile until removal. If the quorum verifier breaks, a delay can itself expose the identity. If the guardians disappear, an active manager can remove them after notice. If both routes fail, there is no further recovery mechanism. A joint fast replacement with consent from manager and quorum is a possible follow-up, with extra authorization rules and no assurance either party will cooperate.

## Local comparison

Solidity 0.8.28, repository Prague settings. Sizes are for FlatSafeOwner. The comparison script runs the owner and recovery tests in disposable projects. Both variants include 376 comparisons with Lean edit decisions and reset checks for all 32 valid global masks. The totals overlap. Reset measurements are isolated calls with two guardian signatures and one acceptance. Signer computation is outside the measurement.

| Variant | Runtime bytes | Extra storage for protection | Reset gas | Tests passed |
|---|---:|---|---:|---:|
| Current candidate with RECOVER | 14,407 | None | 723,930 | 19 |
| RECOVER plus removal notice | 17,044 | Two words per owner when armed | 736,508 | 21 |

Arming cost 332,286 gas in the fixture. Compared with the previous 14,372-byte owner, the extra 35 runtime bytes for the permission exclude the external quorum verifier and the ordinary cost of registering a credential. The protected variant adds 2,672 bytes over the original owner. Its two words store a packed guardian address within the table and deadline, plus the designated profile ID.

[Recovery tests](../../contracts/test/flat/FlatRecovery.t.sol) exercise immediate removal, sibling invalidation, refusal to count a recovery row as the last manager, and recovery after adopting another active profile. [Notice tests](social/Notice.t.sol) exercise alternative reset authorities, edits during notice, expiring requests, removal at the boundary, blocked urgent retirement and recovery before the deadline. They also show that granting spending rights remains possible during notice.

The [Lean model](Flat/Model.lean) includes RECOVER in the rights table. Both the [reference reset](Flat/Reconcile/Model.lean) and [compact reset](Flat/Store/Reset.lean) accept release by a manager or recovery credential. [Social recovery proofs](Flat/Recovery/Social.lean) establish that every reachable recovery row is reusable, global and exclusive. It cannot vote, edit or count as a manager. A live recovery row and a distinct successor with both required approvals suffice for the reference reset. [Loss](Flat/Reconcile/Loss.lean) covers the case where no manager or recovery credential can authorize a way back.

The remaining notice results apply only to the experimental restrictions. For any finite interval of allowed manager actions after protection, the era, exact guardian group and two relevant catalogue entries are unchanged. Under the same verifier observations and signature evidence, a prepared recovery therefore gives the same modeled verdict. The timing lemmas check the bounds of a single removal window. This does not prove Solidity refinement, notice delivery, the complete timer state machine, cryptographic independence, transaction ordering or preservation of account funds.

Run from the repository root with Forge, Lean and patch installed.

~~~sh
python3 formal/flat-owner/social/run.py
python3 formal/flat-owner/check.py
~~~
