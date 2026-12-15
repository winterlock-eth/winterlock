import FlatV.ConfigArgs

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G id : Nat} {tag : B256} {S : List B256}

theorem gate {zero : B256} (fork : CoveredFork s.benvStat.fork) (space : Space M 90000)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: zero :: (args s ++ tag :: S)) M G)
      t_051e_c85 (.done (.returned d))) :
    words s b (mapSlot id 6) % 256 = 0 ∧
    ∃ u m gas, u.getStor = b.getStor ∧ u.logs = b.logs ∧ Space m 90000 ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 id :: (args s ++ tag :: S)) m gas)
        t_0569_c85 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨f,wf,fp,lo,hi⟩ := space
  ow at p
  okec at p
  ow at p
  obr p with ok
  onorm at ok p
  simp only [scratch] at ok
  rw [Nat.and_comm,and_8] at ok
  refine ⟨by unfold words; omega,_,_,_,?_,afterSload_logs ..,⟨f,by mem_disch,?_,lo,hi⟩,p⟩
  · unfold afterSload
    split <;> rfl
  · mem_simp
    exact fp

end Blanc.Lift.FlatSafeOwner.Config
