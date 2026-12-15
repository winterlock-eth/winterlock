import FlatV.InitApply

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct Writes stamp)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {p : Profile} {tag : B256} {S : List B256}

/-- The complete constructor log sequence, in execution order. -/
def bootstrapLogs (s : Sevm) (p : Profile) (pk : Nat) : List Log :=
  firstAdmission s p pk ++ firstRegistration s p pk

theorem firstBook (fork : CoveredFork s.benvStat.fork)
    (room : Room M 1088 99872) (plan : Plan M (profileHash p) pk)
    (stored : Staged s b p pk 11) (dis : Distinct s p pk) (bound : pk < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) t_035a_c13 (.returned d)) :
    Writes s d p pk ∧ stamp s p pk ≠ 0 ∧ FlatSafeOwner.Init.historyRoot s p pk ≠ 0 ∧
      d.stack = S ∧ Space d.memory 15000 ∧
      d.logs = b.logs ++ bootstrapLogs s p pk := by
  obtain ⟨_,_,_,admission,st,left,key,path⟩ := beginPlan fork room plan stored dis run
  have hS := fork.shanghaiOnwards
  ow at path
  obtain ⟨_,_,write,path⟩ := Member.call (k := 17) (by decide) rfl path
  obtain ⟨done,nz,dated,stack,space,events⟩ := firstManager fork left key bound st dis write
  rw [St.self stack rfl] at path
  ow at path
  obtain ⟨_,eq⟩ := ric_ret path
  cases eq
  rw [admission,List.append_assoc] at events
  exact ⟨done,nz,dated,rfl,space,events⟩

theorem finishBook {incoming : List Log} (fork : CoveredFork s.benvStat.fork) (dis : Distinct s p pk)
    (bound : pk < 2^256) (init : Start s d p pk incoming) :
    Writes s d p pk ∧ stamp s p pk ≠ 0 ∧ FlatSafeOwner.Init.historyRoot s p pk ≠ 0 ∧
      d.output = FlatProxy.runtime.toList ∧
      d.logs = incoming ++ bootstrapLogs s p pk := by
  obtain ⟨_,_,_,_,prior,stored,room,plan,_,run,post⟩ := init
  obtain ⟨written,nz,dated,stack,space,events⟩ := firstBook fork room plan stored dis bound run
  obtain ⟨same,logs,out⟩ := post stack space
  exact ⟨fun j => (sto_of_stor (congrFun same) s.currentTarget j).trans (written j),nz,dated,out,by rw [logs,events,prior]⟩

end Blanc.Lift.Init.Member
