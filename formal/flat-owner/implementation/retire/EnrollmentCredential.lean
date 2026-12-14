import FlatV.EnrollmentValid
import FlatV.Enrollment

/-! Interpretation of the enrollment checks under the storage codec. The three
policy fields below are an explicit obligation for a future row-write proof.
Neither the profile identifier nor the material is assumed to match here,
so this result does not authenticate a particular key. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b : Devm} {off : Nat} {w : Flat.Storage.Words}

theorem ValidEnrollment.credential_facts (v : ValidEnrollment s b off) (chain : Nat)
    (addr : scope.read w = keyWord s off 64) (depth : height.read w = keyWord s off 128)
    (mask : Flat.Storage.rights.read w = keyWord s off 160) :
    let k := credential chain w
    k.valid = true ∧
    Agile.kind (scheme k.key) = decide (oneTimeByte s b (keyWord s off 0) ≠ 0) ∧
    (k.rights.manage = true → k.rights.scope = .all ∧ Agile.kind (scheme k.key) = false) := by
  simp only [credential,addr,depth,mask]
  rcases v.kind with ⟨byte,pos,_,tx,specific,_⟩ | ⟨byte,zero,_,_⟩
  · simp only [ite_eq_right pos.ne',ite_eq_right specific.ne',tx,Credential.valid,Credential.treeFor,
      decide_eq_true pos, Bool.true_and,scheme,Agile.kind,decide_eq_true byte]
    refine ⟨by rw [beq_iff_eq]; rfl, trivial, ?_⟩
    intro bad
    exact ((by decide : (8 : Nat).testBit 0 ≠ true) bad).elim
  simp only [zero,scheme,Agile.kind,byte,ne_eq,not_true_eq_false,decide_false]
  refine ⟨?_,rfl,?_⟩
  · by_cases recover : (keyWord s off 160).testBit 5 = true
    · have eq : keyWord s off 160 = 32 := by
        have := v.rights
        simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.reducePow,decide_eq_true_eq] at recover
        omega
      obtain ⟨_,_,_,unscoped⟩ := v.privileged (by rw [eq]; decide)
      rw [eq,unscoped,ite_eq_left rfl]
      rfl
    simp [Credential.valid,recover]
  · intro manage
    have low : keyWord s off 160 &&& 1 ≠ 0 := by
      rw [and_1]
      simp only [Nat.testBit_zero,decide_eq_true_eq] at manage
      omega
    rw [(v.manager low).2, ite_eq_left rfl]
    exact ⟨rfl,rfl⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.ValidEnrollment.credential_facts
