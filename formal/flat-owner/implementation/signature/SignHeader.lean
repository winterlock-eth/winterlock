import FlatV.SignDefs
import FlatV.RetireDecode
import FlatV.EnrollmentDecode

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The ABI decoder rejects high bits in either header word. -/
theorem header {ptr : Nat} {last : B256} (hp : ptr < 2^65)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: last :: tag :: S) M G)
      t_4a88_c208 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (cdw s (ptr+32)) :: Nat.toB256 (cdw s ptr) :: S) M gas ∧
      cdw s ptr < 2^128 ∧ cdw s (ptr+32) < 256 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 160) (by decide) rfl p
  obtain ⟨_,rfl,small⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 182) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,narrow⟩ := arg8 a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [Nat.mod_eq_of_lt (by omega : ptr < 2^256)] at small
  rw [Nat.mod_eq_of_lt (by omega : ptr+32 < 2^256)] at narrow ⊢
  exact ⟨_,rfl,small,narrow⟩

theorem start_bounds (s : Sevm) : 32 ≤ start s ∧ start s ≤ 416 := by
  unfold start
  split <;> decide

theorem headerBranch {u v w x y z : B256}
    (hk : kind s < 256)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (kind s) :: Nat.toB256 (row s) ::
      u :: v :: w :: x :: y :: z :: S) M G) t_29bc_c188 (.done (.returned d))) :
    kind s ≤ 2 ∧ ∃ g, SFunc.RunCut prog s [] (St b (Nat.toB256 (start s) :: Nat.toB256 0 ::
      u :: v :: w :: x :: Nat.toB256 (kind s) :: Nat.toB256 (row s) :: S) M g)
      t_29e8_c52 (.done (.returned d)) := by
  ow at p
  obr p with enough
  onorm at enough
  refine ⟨by omega,?_⟩
  ow at p
  rcases ric_branch p with ⟨ne,_,p⟩ | ⟨eq,_,p⟩
  · onorm at ne
    rw [mask8,Nat.mod_eq_of_lt hk] at ne
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    rw [start,ite_eq_right (by omega : kind s ≠ 2)]
    exact ⟨_,p⟩
  onorm at eq
  rw [mask8,Nat.mod_eq_of_lt hk] at eq
  swalk 2 at p
  rw [start,ite_eq_left (by omega : kind s = 2)]
  exact ⟨_,p⟩

end Blanc.Lift.FlatSafeOwner.Sign
