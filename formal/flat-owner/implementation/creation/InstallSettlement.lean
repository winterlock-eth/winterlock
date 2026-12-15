import FlatV.InstallClean

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift Flat Flat.Storage Flat.Policy
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct Frame settlement)
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {msg : Msg} {raw post : Devm} {pk : Nat} {p : Profile}
  {reads : Agile.Row → Scheme → Prop}

/-- A forward walk only needs to reach a normal halt within its budget.
The existing constructor refinement supplies the returned code and storage.
The remaining gas covers the fixed 45-byte deposit. -/
theorem installs {cost : Nat} (image : msg.code = creation (args p pk)) (bounds : Bounds p pk)
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (dis : Distinct (frame msg) p pk)
    (frames : ∀ r v, reads r v → Frame (frame msg) p pk r v)
    (gas : cost + 9000 ≤ msg.gas)
    (run : Runs 0 (frame msg) (entry msg) (.ok raw)) (spent : msg.gas - raw.gasLeft ≤ cost) :
    ∃ post, processCreateMessage msg = .ok post ∧ Installed msg post p pk reads ∧
      post.gasLeft = raw.gasLeft - 9000 ∧ msg.gas - (cost + 9000) ≤ post.gasLeft := by
  obtain ⟨after,exec,result,charged⟩ :=
    install image bounds create fork zero dis frames run (raw_clean image fork run) (fun _ => by omega)
  exact ⟨after,exec,result,charged,by omega⟩

/-- Exact budget transfer, including an arbitrary caller reserve. Both directions
derive the constructor's code and storage result from the execution. -/
theorem creation_iff (image : msg.code = creation (args p pk)) (bounds : Bounds p pk)
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (dis : Distinct (frame msg) p pk)
    (frames : ∀ r v, reads r v → Frame (frame msg) p pk r v) (reserve : Nat) :
    (∃ post, processCreateMessage msg = .ok post ∧ Installed msg post p pk reads ∧
      reserve ≤ post.gasLeft) ↔
    (∃ raw, Runs 0 (frame msg) (entry msg) (.ok raw) ∧ reserve + 9000 ≤ raw.gasLeft) := by
  constructor
  · rintro ⟨d,exec,result,budget⟩
    obtain ⟨r,run,ok,enough⟩ := settlement msg d create fork zero exec result.clean
    obtain ⟨z,created,_,paid⟩ := install image bounds create fork zero dis frames run ok enough
    rw [exec] at created
    cases created
    have remaining := enough (constructor_frame image bounds fork dis run).2.2.2.2.2.2.2.2.1
    exact ⟨r,run,by omega⟩
  · rintro ⟨r,run,gas⟩
    obtain ⟨d,exec,result,paid⟩ :=
      install image bounds create fork zero dis frames run (raw_clean image fork run) (fun _ => by omega)
    exact ⟨d,exec,result,by omega⟩

end Blanc.Lift.Init.Member
