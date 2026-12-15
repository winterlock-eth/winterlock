import FlatV.SignSlice
import FlatV.SignVoteMemory

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem decrement {h : Nat} (lo : h ≠ 0) (hi : h < 256)
    (run : SFunc.Run prog s (St b (Nat.toB256 h :: Nat.toB256 1 :: tag :: S) M G)
      t_3977_c113 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (h-1) :: S) M gas := by
  have p := run.cut
  ow at p
  obrto p with good
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  have minus : Nat.toB256 (2^256 + h - 1) = Nat.toB256 (h-1) := by
    apply toB256_congr
    omega
  simp only [Nat.reducePow] at minus
  erw [mask8,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : h < 2^256),minus] at eq
  cases eq
  exact ⟨_,rfl⟩

theorem twice {a : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 2 :: Nat.toB256 a :: tag :: S) M G)
      t_3990_c114 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (2*a) :: S) M gas := by
  have p := run.cut
  ow at p
  obrto p with good
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  rw [Nat.mul_comm a 2] at eq
  cases eq
  exact ⟨_,rfl⟩

theorem short49 {cond : B256}
    (p : SFunc.RunCut prog s [] (St b (cond :: S) M G) t_283c_c50 (.done (.returned d))) :
    cond = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b S M g) t_2873_c50 (.done (.returned d)) := by
  ow at p
  obr p with good
  exact ⟨eqCheck_ne_zero good,_,p⟩

theorem short48 {cond : B256}
    (p : SFunc.RunCut prog s [] (St b (cond :: S) M G) t_27fd_c49 (.done (.returned d))) :
    cond = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b (cond :: S) M g) t_2803_c49 (.done (.returned d)) := by
  ow at p
  obrto p with good
  · exact ⟨good,_,p⟩
  exact False.elim (good (short49 p).1)

end Blanc.Lift.FlatSafeOwner.Sign
