import FlatV.D6Slice
import FlatV.D6Bounds
namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}
    {flag seed root : B256}

theorem gate (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (flag :: seed :: root :: Nat.toB256 0 :: (args s ++ tag :: S)) M G)
      t_014c_c7 (.done (.returned d))) :
    flag = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b (seed :: root :: Nat.toB256 0 :: (args s ++ tag :: S)) M g)
      t_015b_c7 (.done (.returned d)) := by
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨h,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    simp only [List.set] at p
    exact (rejected ok p).elim
  exact ⟨eqCheck_ne_zero h,_,p⟩

theorem gate6 (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (flag :: seed :: root :: Nat.toB256 0 :: (args s ++ tag :: S)) M G)
      t_0138_c6 (.done (.returned d))) :
    flag = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b (flag :: seed :: root :: Nat.toB256 0 :: (args s ++ tag :: S)) M g)
      t_013e_c6 (.done (.returned d)) := by
  ow at p
  obrto p with h
  · exact ⟨h,_,p⟩
  exact (h (gate ok p).1).elim

end Blanc.Lift.D6Profile
