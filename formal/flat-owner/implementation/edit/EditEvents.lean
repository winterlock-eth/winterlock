import FlatV.EditCalls
import FlatV.EditPack

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G : Nat} {S : List B256}

private theorem eventKey {ptr tag : B256}
    (room : Room M f managerSpace)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: ptr :: tag :: S) M G)
      t_3235_c121 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+192) :: S) m gas ∧ Room m f managerSpace := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold managerSpace at hi
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  refine ⟨_,_,rfl,by mem_disch,?_,lo,hi⟩
  mem_simp
  exact fp

theorem eventRoom {q k x a hp c t e ptr target h j : B256}
    (room : Room M f managerSpace)
    (p : SFunc.RunCut prog s [] (St b (q :: k :: x :: a :: hp :: c :: t :: e :: ptr ::
      target :: h :: j :: S) M G) events (.done (.returned d))) : Space d.memory managerSpace := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold managerSpace at hi
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  obtain ⟨_,_,run,p⟩ := call (k := 121) (by decide) rfl p
  obtain ⟨_,_,rfl,room⟩ := eventKey (f := f) (by
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) run
  obtain ⟨wf1,fp1,_,_⟩ := room
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [St.memory]
  refine ⟨f,by mem_disch,?_,lo,hi⟩
  mem_simp
  exact fp1

end Blanc.Lift.FlatSafeOwner.Edit
