import FlatV.D6Read
import FlatV.D6Gate
namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem bind (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (sd : cdw s 292 < 2^128)
    (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (0 :: Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 0 :: (args s ++ tag :: S)) M G) t_013e_c6 (.done (.returned d))) :
    cdw s 68 = keyOf (cdw s 260) (cdw s 292) ∧
    ∃ m g, Mem.Wf m ∧ mword m 64 = Nat.toB256 256 ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
        Nat.toB256 0 :: (args s ++ tag :: S)) m g) t_015b_c7 (.done (.returned d)) := by
  simp only [args,List.cons_append,List.nil_append] at p
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 14) (by decide) rfl p
  obtain ⟨m,_,rfl,wf,fp⟩ := commit wf fp sd a
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨h,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    simp only [List.set] at p
    exact (rejected ok p).elim
  refine ⟨?_,m,_,wf,fp,p⟩
  have a := cdw_lt s 68
  have v : keyOf (cdw s 260) (cdw s 292) < 2^256 := Hk_lt _
  simp only [Nat.reducePow] at a v
  onorm at h
  omega
end Blanc.Lift.D6Profile
