import FlatV.ResetCopy
import FlatV.EditRows

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f free G u k : Nat} {tag : B256}
  {S : List B256} {dest : SFunc}

def rootKey (s : Sevm) : SigningKey := ⟨cdw s 100,cdw s 132,0⟩

structure RootAt (s : Sevm) (m : Mem) (ptr : Nat) : Prop where
  key : KeyFrame m ptr (rootKey s)
  scope : mword m (ptr+64) = Nat.toB256 0
  start : mword m (ptr+96) = Nat.toB256 0
  rights : mword m (ptr+160) = Nat.toB256 3

/-- Both call sites use the same straight-line sequence with different continuations. -/
private def jumpTo (k : Nat) : SFunc → SFunc
  | .next op rest => .next op (jumpTo k rest)
  | .jump _ => .jump k
  | other => other

private theorem reserve (room : Room M free (192+u))
    (p : SFunc.RunCut prog s [] (St b S M G) (jumpTo k (tailAt 1 t_0c0e_c12))
      (.done (.returned d))) :
    ∃ m gas, Room m (free+192) u ∧ Keeps M m free ∧
      SFunc.RunCut prog s [] (St b S m gas) (jumpTo k (tailAt 45 t_0c0e_c12))
        (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  walk 44 at p
  onorm at p
  rw [fp] at p
  onorm at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,p⟩
  · mem_simp
  intro i l u
  unfold mword
  mem_simp

private theorem assign (next : prog[k]? = some dest) (room : Room M free (192+u))
    (outside : f+128 ≤ free) (lo : 128 ≤ f)
    (profile : mword M (f+64) = Nat.toB256 (cdw s 100))
    (material : mword M (f+96) = Nat.toB256 (cdw s 132))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: tag :: S) M G)
      (jumpTo k (tailAt 45 t_0c0e_c12)) (.done (.returned d))) :
    ∃ m gas, Room m (free+192) u ∧ Keeps M m free ∧ RootAt s m free ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 free :: S) m gas) dest (.done (.returned d)) := by
  obtain ⟨wf,fp,low,hi⟩ := room
  unfold mword at profile material
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by simp) next p
  onorm at p
  rw [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,Nat.add_comm 64 f,
    Nat.add_comm 96 f,profile,material,List.set] at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,?_,p⟩
  · mem_simp
  · intro j l u
    unfold mword
    mem_simp
  refine ⟨⟨low,by omega,cdw_lt ..,(by decide : 0 < 256),?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [mword,rootKey]; mem_simp

private theorem constructRoot (next : prog[k]? = some dest)
    (plan : PlanAt s M f) (room : Room M free (384+u)) (outside : f+128 ≤ free)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: tag :: S) M G)
      (jumpTo k (tailAt 1 t_0c0e_c12)) (.done (.returned d))) :
    ∃ m gas, Room m (free+384) u ∧ Keeps M m free ∧ RootAt s m (free+192) ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 (free+192) :: S) m gas) dest (.done (.returned d)) := by
  rw [show 384+u = 192+(192+u) by omega] at room
  obtain ⟨_,_,r,first,p⟩ := reserve room p
  have lo := plan.lo
  obtain ⟨_,_,left,last,root,p⟩ := assign next r (by omega) lo
    ((first _ (by omega) (by omega)).trans plan.profile)
    ((first _ (by omega) (by omega)).trans plan.material) p
  rw [show free+192+192 = free+384 by omega] at left
  exact ⟨_,_,left,first.thenKeep last (by omega),root,p⟩

/-- Root key supplied to the successor's proof-of-possession check. -/
theorem root (plan : PlanAt s M f) (room : Room M free (384+u)) (outside : f+128 ≤ free)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: Nat.toB256 3191 :: S) M G)
      t_0c0e_c12 (.done (.returned d))) :
    ∃ m gas, Room m (free+384) u ∧ Keeps M m free ∧ RootAt s m (free+192) ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 (free+192) :: S) m gas) t_0c77_c94
        (.done (.returned d)) := by
  obtain ⟨_,p⟩ := ric_dest p
  exact constructRoot (k := 94) (tag := Nat.toB256 3191) rfl plan room outside p

/-- The installation path reconstructs the same key after updating the era. -/
theorem rootInstall (plan : PlanAt s M f) (room : Room M free (384+u)) (outside : f+128 ≤ free)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: Nat.toB256 6879 :: S) M G)
      (tailAt 148 t_1911_c137) (.done (.returned d))) :
    ∃ m gas, Room m (free+384) u ∧ Keeps M m free ∧ RootAt s m (free+192) ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 (free+192) :: S) m gas) t_1adf_c149
        (.done (.returned d)) := by
  exact constructRoot (k := 149) (tag := Nat.toB256 6879) rfl plan room outside p

end Blanc.Lift.FlatSafeOwner.Reset
