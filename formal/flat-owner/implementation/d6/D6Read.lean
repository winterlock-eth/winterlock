import FlatV.D6Slice
import FlatV.D6Commit

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem readKey (p : SFunc.RunCut prog s [] (St b (Nat.toB256 0 :: (args s ++ tag :: S)) M G)
      t_00e8_c5 (.done (.returned d))) :
    cdw s 292 < 2^128 ∧
    ∃ g, SFunc.RunCut prog s [] (St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 0 :: (args s ++ tag :: S)) M g)
      t_0104_c5 (.done (.returned d)) := by
  simp only [args,List.cons_append,List.nil_append] at p
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 17) (by decide) rfl p
  obtain ⟨_,rfl⟩ := sliced a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 13) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,sd⟩ := decodeKey a
  exact ⟨sd,_,p⟩
end Blanc.Lift.D6Profile
