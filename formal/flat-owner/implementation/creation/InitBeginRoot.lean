import FlatV.InitPlan

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G id pk : Nat} {tag : B256}
    {S : List B256}

def initialFields (id pk j : Nat) :=
  if j = 0 then id else if j = 32 then pk else if j = 160 then 3 else 0

private theorem reserve (room : Room M 1248 99712)
    (q : SFunc.RunCut prog s [] (St b S M G) (tailAt 172 t_0359_c13) (.done (.returned d))) :
    ∃ m gas, Room m 1440 99520 ∧ Keeps M m 1248 ∧
      SFunc.RunCut prog s [] (St b S m gas) (tailAt 216 t_0359_c13) (.done (.returned d)) := by
  obtain ⟨wf,fp,_,_⟩ := room
  walk 44 at q
  onorm at q
  rw [fp] at q
  onorm at q
  refine ⟨_,_,⟨by mem_disch,?_,by decide,by decide⟩,?_,q⟩
  · mem_simp
  intro i l u
  unfold mword
  mem_simp

theorem initialKey (room : Room M 1248 99712) (plan : Plan M id pk)
    (q : SFunc.RunCut prog s [] (St b (Nat.toB256 832 :: Nat.toB256 1231 :: S) M G)
      (tailAt 172 t_0359_c13) (.done (.returned d))) :
    ∃ m gas, Room m 1632 99328 ∧ Edit.MemoryKey m 1440 (initialFields id pk) ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 1440 :: S) m gas) t_04cf_c16
        (.done (.returned d)) := by
  obtain ⟨m,_,⟨wf,fp,_,_⟩,keep,q⟩ := reserve room q
  have prof := (keep 896 (by decide) (by decide)).trans plan.profile
  have mat := (keep 928 (by decide) (by decide)).trans plan.material
  unfold mword at prof mat
  ow at q
  obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
  onorm at q
  rw [fp] at q
  onorm at q
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,prof,mat,List.set] at q
  refine ⟨_,_,⟨by mem_disch,?_,by decide,by decide⟩,⟨?_,?_,?_,?_,?_,?_⟩,q⟩
  · mem_simp
  all_goals simp only [mword,initialFields,Nat.reduceAdd,Nat.reduceEqDiff,↓reduceIte]; mem_simp

end Blanc.Lift.Init.Member
