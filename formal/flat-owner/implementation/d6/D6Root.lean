import FlatV.D6Gate
namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}
theorem rootChecked (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 0 :: (args s ++ tag :: S)) M G)
      t_0104_c5 (.done (.returned d))) :
    cdw s 260 ≠ 0 ∧ cdw s 260 % 2^64 = 0 ∧
    ∃ g, SFunc.RunCut prog s [] (St b (0 :: Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 0 :: (args s ++ tag :: S)) M g) t_013e_c6 (.done (.returned d)) := by
  ow at p
  simp only [List.set] at p
  obrto p with h
  · ow at p
    obrto p with v
    swap
    · exact (v (gate ok p).1).elim
    simp only [v] at p
    refine ⟨?_,?_,_,p⟩
    all_goals
      have bound := cdw_lt s 260
      simp only [Nat.reducePow] at bound
      onorm at h v
      omega
  exact (h (gate6 ok p).1).elim
end Blanc.Lift.D6Profile
