import FlatV.InitCalls

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G : Nat} {S : List B256}

def rowEvents := tailAt 306 t_05d7_c19

private theorem eventKey {ptr tag : B256}
    (room : Room M f 15000)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: ptr :: tag :: S) M G)
      t_0aac_c26 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+192) :: S) m gas ∧ Room m f 15000 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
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

theorem eventRoom {q k x a hp c t e ptr target h : B256}
    (room : Room M f 15000)
    (p : SFunc.RunCut prog s [] (St b (q :: k :: x :: a :: hp :: c :: t :: e :: ptr ::
      target :: h :: S) M G) rowEvents (.done (.returned d))) :
    d.getStor = b.getStor ∧ d.stack = S ∧ Space d.memory 15000 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  obtain ⟨_,_,run,p⟩ := call (k := 26) (by decide) rfl p
  obtain ⟨_,_,rfl,room⟩ := eventKey (f := f) (by
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) run
  obtain ⟨wf1,fp1,_,_⟩ := room
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨?_,?_,?_⟩
  · rfl
  · rfl
  rw [St.memory]
  refine ⟨f,by mem_disch,?_,lo,hi⟩
  mem_simp
  exact fp1

end Blanc.Lift.Init.Member
