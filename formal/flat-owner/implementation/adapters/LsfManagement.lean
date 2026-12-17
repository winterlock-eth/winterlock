import FlatV.LsfOwner
import FlatV.CatalogSuccess
import FlatV.UpdateSuccess
import FlatV.RecoverSuccess

/-! `configure`, `edit` and `reset` signed with leanSphincs-f keys, from the reference
verifier's acceptance. A key reaches the verified runtime in one of two ways (`LsfRoute`):
built-in profile 1, where the owner calls the runtime at the pinned address, or a configured
table profile (code 0) whose adapter is `LeanSphincsProfile` and whose dependency is the
runtime. Either way `LsfSignature.walk` gives the `VerifyWalk` the three actions take, so
neither the verifier's answer nor the execution of the owner is a hypothesis. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

/-- How the owner reaches the leanSphincs-f verifier for the key `id`: built-in profile 1
with the verified runtime at the pinned address, or a configured table profile (code 0)
that is present (its stored code hashes match), whose adapter is `LeanSphincsProfile` and
whose dependency is the verified runtime. -/
def LsfRoute (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  (builtinCode id = 1 ∧ b.getCode lsfDependency = LeanSphincsFVerifier.code) ∨
  (builtinCode id = 0 ∧ ProfilePresent b (tableAt (sto b s.currentTarget) (mapSlot id 4)) ∧
    LsfPins s b (tableAt (sto b s.currentTarget) (mapSlot id 4)) ∧
    (tableAt (sto b s.currentTarget) (mapSlot id 4)).parameters = 0)

/-- A leanSphincs-f signature by the key `id` with material `key` on `digest`, whose proof
is the `len` call-data bytes at `ptr`: the key is reusable (height 0), its profile is
admitted and not retired (`gate`), it reaches the verified runtime (`route`), and the
reference verifier accepts the proof. -/
structure LsfSignature (s : Sevm) (b : Devm) (id key height digest : Nat) (ptr len : B256) : Prop where
  reusable : height = 0
  gate : Gate s b id
  route : LsfRoute s b id
  valid : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest)
    ((s.data.sliceD ptr.toNat len.toNat 0).map UInt8.toNat) = true

/-- A leanSphincs-f signature supplies the walk of `_verify` (index 0): through
`VerifyWalk.lsf` on the built-in route and `VerifyWalk.table` on the adapter route. The
reference verifier accepts only 4,660-byte proofs, so the slice has that length. -/
theorem LsfSignature.walk {id key height digest : Nat} {ptr len : B256}
    (fork : CoveredFork s.benvStat.fork) (depth : 2 ≤ s.depth)
    (hid : id < 2^256) (hk : key < 2^256) (hd : digest < 2^256)
    (signed : LsfSignature s b id key height digest ptr len) :
    VerifyWalk s b id key height digest 0 ptr len := by
  have n := lsf_length signed.valid
  rw [sliceD_length] at n
  have e : len = Nat.toB256 4660 := by
    apply B256.toNat_inj
    rw [toNat_toB256', n]
    decide
  have ok := signed.valid
  rw [n] at ok
  rw [e, signed.reusable]
  rcases signed.route with ⟨c1, code⟩ | ⟨c0, present, pins, params⟩
  · exact VerifyWalk.lsf fork signed.gate c1 hid (lsf_extHash code) (lsf_direct fork (by omega) code ok)
  · exact VerifyWalk.table fork signed.gate c0 hid (by decide) (by decide) (by decide) present
      (lsf_accepts fork depth pins (by unfold tableAt; exact Nat.mod_lt _ (by decide)) params hk hd ok)

/-- `configure` signed with the issuer's leanSphincs-f key, from the reference verifier's
acceptance. The premises are `Catalog.Ready`'s, with the signature in place of the walk. -/
theorem lsf_configure_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Config.selector)
    (write : s.isStatic = false) (shape : Catalog.ConfigShape s)
    (deadline : s.benvStat.time.toNat ≤ Config.configDeadline s)
    (issuer : Manager s b (Nat.toB256 (cdw s 4))) (survivor : Manager s b (Nat.toB256 (cdw s 292)))
    (sep : ManagerReads s b (cdw s 292) (Catalog.Kept (Config.targetId s)))
    (genesis : GenesisHashes s b)
    (unretired : sto b s.currentTarget (mapSlot (Config.targetId s) 5) / 2^64 % 256 = 0)
    (unadmitted : cdw s 228 ≠ 0 → ¬ admittedFlag (sto b s.currentTarget) (Config.targetId s))
    (present : cdw s 228 ≠ 0 → PresentFor b (Config.targetId s) (Config.proposed s))
    (dependency : cdw s 228 ≠ 0 → builtinCode (Config.targetId s) ≠ 0 →
      (b.getCode (Nat.toB256 (Config.proposed s).dependency).toAdr).toList ≠ [])
    (depth : 2 ≤ s.depth)
    (signed : LsfSignature s b (rowView s b (cdw s 4)).id (rowView s b (cdw s 4)).material
      (rowView s b (cdw s 4)).height (Catalog.signedDigest s b) (Config.configPtr s) (Config.configLen s))
    (gas : 3780000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Config.Authorized s b ∧ Config.Effect s b post ∧
      Manager s post (Nat.toB256 (cdw s 292)) ∧ ∀ out, Exec 0 s b out → out = .ok post :=
  Catalog.succeeds image fresh fork value sel
    ⟨write, shape, deadline, issuer, survivor, sep, genesis, unretired,
      signed.walk fork depth (rowView_id_lt s b _) (Sign.rowView_material_lt s b _)
        (by unfold Catalog.signedDigest Config.configDigestWord statementWord; exact Hk_lt _),
      unadmitted, present, dependency⟩ gas

/-- A possession proof for a reusable `next` key in leanSphincs-f: the signature on the
role-1 digest with the `next` key's root (height 0). -/
theorem LsfSignature.possession (fork : CoveredFork s.benvStat.fork) (depth : 2 ≤ s.depth)
    (signed : LsfSignature s b (cdw s 68) (keyWord s 68 32) 0 (Edit.editHash s b 1 (Edit.grantDeadline s))
      (Edit.slicePtr s 292) (Edit.sliceLen s 292))
    (fact : Edit.factHash 2 (cdw s 68) ≠ 0) : Update.Possession s b :=
  ⟨signed.walk fork depth (cdw_lt _ _) (cdw_lt _ _)
    (by unfold Edit.editHash statementWord; exact Hk_lt _), fact⟩

/-- `edit` signed with the issuer's leanSphincs-f key, from the reference verifier's
acceptance. The premises are `Update.Prepared`'s, with the signature in place of the
grant's walk; a reusable `next` key's possession proof is a `VerifyWalk` in `change`
(`LsfSignature.possession` for a leanSphincs-f key). -/
theorem lsf_edit_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Edit.selector)
    (write : s.isStatic = false) (shape : Update.EditShape s)
    (now : s.benvStat.time.toNat ≤ cdw s (Edit.grantPos s))
    (genesis : GenesisHashes s b) (self : (selfCode s b).toList ≠ [])
    (allow : Edit.Allowed s b) (fields : Edit.Fits s 68)
    (change : if cdw s 68 = 0 then Update.Removal s b else Update.Enrollment s b)
    (survivor : Update.SurvivorAfter s b)
    (depth : 2 ≤ s.depth)
    (signed : LsfSignature s b (Edit.lookup s b 4).id (Edit.lookup s b 4).material
      (Edit.lookup s b 4).height (Edit.editHash s b 0 (Edit.grantDeadline s)) (Edit.grantPtr s) (Edit.grantLen s))
    (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Edit.Survivor s post ∧ Edit.Answer s b ∧
      (if cdw s 68 = 0 then (∃ o, Edit.Removed s b o post) ∧ Edit.lookup s post 36 = blank ∧
        cdw s 324 ≠ cdw s 36 else ∃ o, Edit.Applied s b o post) ∧
      ∀ out, Exec 0 s b out → out = .ok post :=
  Update.succeeds image fresh fork value sel
    ⟨write, shape, now, genesis, self, allow, fields,
      signed.walk fork depth (rowView_id_lt s b _) (Sign.rowView_material_lt s b _)
        (by unfold Edit.editHash statementWord; exact Hk_lt _),
      change, survivor⟩ gas

/-- `reset` with the release signed by the issuer's leanSphincs-f key and the acceptance by
the successor's built-in leanSphincs-f key (profile 1), from the reference verifier's
acceptances. The premises are `Recover.Prepared`'s, with the two signatures in place of the
walks; the successor's pinned code hash follows from its signature's route. -/
theorem lsf_reset_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Reset.selector)
    (common : Recover.Common s b) (depth : 2 ≤ s.depth)
    (release : LsfSignature s b (rowView s b (cdw s 4)).id (rowView s b (cdw s 4)).material
      (rowView s b (cdw s 4)).height (Reset.resetHash s b 0 (Reset.releaseDeadline s))
      (Reset.ptrAt s (Reset.releasePos s)) (Reset.lenAt s (Reset.releasePos s)))
    (acceptance : LsfSignature s b (cdw s 100) (cdw s 132) 0 (Reset.resetHash s b 1 (Reset.acceptDeadline s))
      (Reset.ptrAt s (Reset.acceptPos s)) (Reset.lenAt s (Reset.acceptPos s)))
    (successor : builtinCode (cdw s 100) = 1)
    (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Reset.Authorized s b ∧
      Edit.factHash 3 (rowView s b (cdw s 4)).id ≠ 0 ∧ Edit.factHash 4 (cdw s 100) ≠ 0 ∧
      Reset.Applied s b post ∧ Reset.Effect s b post ∧ Manager s post (Nat.toB256 (cdw s 68)) ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  have pinned : extHash b (Nat.toB256 (builtinProfile (builtinCode (cdw s 100))).dependency).toAdr =
      Nat.toB256 (builtinProfile (builtinCode (cdw s 100))).dependencyRuntime := by
    rcases acceptance.route with ⟨_, code⟩ | ⟨c0, _⟩
    · rw [successor]
      exact lsf_extHash code
    · rw [successor] at c0
      exact absurd c0 (by decide)
  exact Recover.succeeds image fresh fork value sel
    { toCommon := common
      release := release.walk fork depth (rowView_id_lt s b _) (Sign.rowView_material_lt s b _)
        (by unfold Reset.resetHash statementWord; exact Hk_lt _)
      acceptance := acceptance.walk fork depth (cdw_lt _ _) (cdw_lt _ _)
        (by unfold Reset.resetHash statementWord; exact Hk_lt _)
      nextBuiltin := by rw [successor]; decide
      nextPinned := pinned } gas

end Blanc.Lift.FlatSafeOwner.Live
