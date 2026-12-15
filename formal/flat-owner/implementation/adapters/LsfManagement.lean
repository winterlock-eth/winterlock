import FlatV.LsfApproval
import FlatV.CatalogSuccess
import FlatV.UpdateSuccess
import FlatV.RecoverSuccess

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

/-- A reference signature on the exact key, digest and unpadded slice
selected by the owner. Each authorization pins its own profile. -/
structure LsfSignature (s : Sevm) (b : Devm) (id key index height : Nat)
    (digest ptr len : B256) : Prop where
  reusable : height = 0
  lane : index = 0
  pins : LsfPins s b (evmProfile s b id)
  params : (evmProfile s b id).parameters = 0
  valid : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest.toNat)
    ((s.data.sliceD ptr.toNat len.toNat 0).map UInt8.toNat) = true

theorem LsfSignature.approval {id key index height : Nat} {digest ptr len : B256}
    (signed : LsfSignature s b id key index height digest ptr len)
    (fork : CoveredFork s.benvStat.fork) (depth : 2 ≤ s.depth) (bound : key < 2^256) :
    Approval s b id key index height digest ptr len := by
  rw [signed.reusable,signed.lane]
  exact lsf_approval fork depth signed.pins signed.params bound signed.valid

theorem lsf_configure_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Config.selector) (off : cdw s 260 = 320)
    (fits : 356 + cdw s 324 ≤ s.data.length) (depth : 2 ≤ s.depth)
    (ok : Catalog.Ready s b LsfSignature) (gas : 3700000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Config.Authorized s b ∧ Config.Effect s b post ∧
      Manager s post (Nat.toB256 (cdw s 292)) ∧ ∀ out, Exec 0 s b out → out = .ok post :=
  Catalog.succeeds image fresh fork value sel off fits
    ⟨ok.change,ok.issuer,ok.clear,ok.flag,ok.cap,ok.approval.approval fork depth (sto_lt ..)⟩ gas

/-- Only the reusable branch requests possession. A tree has an empty
possession slice, and a deletion has no enrollment at all. -/
theorem lsf_edit_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Edit.selector) (depth : 2 ≤ s.depth)
    (ok : Update.Prepared s b LsfSignature) (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Edit.Survivor s post ∧
      (if cdw s 68 = 0 then Edit.Removed s b post ∧ Edit.lookup s post 36 = blank ∧
        cdw s 324 ≠ cdw s 36 else Edit.Applied s b post ∧ Edit.Authorizations s b) ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  refine Update.succeeds image fresh fork value sel
    ⟨ok.write,ok.head,ok.first,ok.second,ok.limit,ok.issuer,ok.enabled,ok.target,ok.hint,
     ok.fields,ok.allow,ok.grant.approval fork depth (sto_lt ..),?_⟩ gas
  have branch := ok.change
  split
  · next h => rwa [ite_eq_left h] at branch
  · next h =>
      rw [ite_eq_right h] at branch
      refine ⟨branch.enabled,branch.material,branch.nonzero,branch.rights,branch.kind,
        branch.none,?_,branch.place⟩
      intro reusable
      obtain ⟨sig,nz⟩ := branch.accept reusable
      exact ⟨sig.approval fork depth (cdw_lt ..),nz⟩

/-- Release and acceptance bind different roles under the pre-reset
domain. Either a manager or a recovery credential may authorize release. -/
theorem lsf_reset_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Reset.selector) (depth : 2 ≤ s.depth)
    (ok : Recover.Prepared s b LsfSignature) (gas : 7500000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Reset.Authorized s b ∧
      Reset.releaseFact s b ≠ 0 ∧ Reset.acceptFact s ≠ 0 ∧ Reset.Applied s b post ∧
      Manager s post (Nat.toB256 (cdw s 68)) ∧ ∀ out, Exec 0 s b out → out = .ok post :=
  Recover.succeeds image fresh fork value sel
    ⟨ok.write,ok.first,ok.second,ok.limit,ok.issuer,ok.enabled,ok.power,ok.advance,ok.era,ok.distance,
     ok.row,ok.material,ok.reusable,ok.distinct,ok.release.approval fork depth (sto_lt ..),
     ok.acceptance.approval fork depth (cdw_lt ..),ok.install⟩ gas

end Blanc.Lift.FlatSafeOwner.Live
