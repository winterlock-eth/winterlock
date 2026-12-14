import FlatV.EditFront
import FlatV.EditReach
import FlatV.EditTransfer

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d checked : Devm} {before : Mem}

/-- Validation, copy and final row writer on the non-deletion path. -/
structure Evidence (s : Sevm) (b d checked : Devm) (before : Mem) : Prop where
  target : cdw s 36 < 2^128
  initial : checked.getStor = b.getStor
  validation : ∃ gas tag stack after, SFunc.Run prog s
    (St checked (Nat.toB256 68 :: tag :: stack) checked.memory gas) t_1d3d_c122 (.returned after)
  writer : ∃ base g x y z a b1 c e f tag rest raw,
    SFunc.RunCut prog s [] (St base (x :: y :: z :: a :: b1 :: c :: e :: f :: Nat.toB256 68 ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: rest) before g)
        t_0f76_c15 (.done (.returned raw)) ∧ d.getStor = raw.getStor

/-- PC 0 to both helpers. No memory invariants are assumed at internal calls. -/
theorem edit_path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    ∃ checked before, Evidence s b d checked before := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,init,finalStorage,_,size,_,body⟩ := dispatch image fresh sel run
  obtain ⟨checked,_,_,_,_,same,val,_,m,_,_,_,_,path⟩ := reach fork nz body
  exact ⟨checked,m,size,same.trans init,⟨_,_,_,_,val⟩,
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,path,finalStorage⟩⟩

theorem Evidence.stored (ev : Evidence s b d checked before)
    (fork : CoveredFork s.benvStat.fork) (free : Space before writeSpace) :
    Stored s d (mapSlot (cdw s 36) 3) 68 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,p,same⟩ := ev.writer
  exact (transfer fork ev.target free p).transport same

/-- The outstanding hypotheses are memory facts at the witnessed calls.
The profile classification refers to storage at entry, even if a later
write were to alias a profile slot. -/
theorem Evidence.credential (ev : Evidence s b d checked before)
    (fork : CoveredFork s.benvStat.fork) (validationSpace : Space checked.memory 192)
    (free : Space before writeSpace) :
    let slot := mapSlot (cdw s 36) 3
    let k := Flat.Storage.credential (chainOf s) (row s d slot)
    ValidEnrollment s checked 68 ∧ Stored s d slot 68 ∧ k.valid = true ∧
    Agile.kind (scheme k.key) = decide (oneTimeByte s b (keyWord s 68 0) ≠ 0) ∧
    (k.rights.manage = true → k.rights.scope = .all ∧ Agile.kind (scheme k.key) = false) := by
  obtain ⟨_,_,_,_,run⟩ := ev.validation
  have v := enrollment_valid (n := 0) validationSpace fork run
  have post := ev.stored fork free
  have facts := v.credential_facts (chainOf s) post.account post.depth post.mask
  unfold oneTimeByte at facts
  rw [sto_of_stor (congrFun ev.initial)] at facts
  exact ⟨v,post,facts⟩

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_path
#print axioms Blanc.Lift.FlatSafeOwner.Edit.copy
#print axioms Blanc.Lift.FlatSafeOwner.Edit.install
#print axioms Blanc.Lift.FlatSafeOwner.Edit.Evidence.stored
#print axioms Blanc.Lift.FlatSafeOwner.Edit.Evidence.credential
#eval Blanc.Lift.FlatSafeOwner.Edit.selector
