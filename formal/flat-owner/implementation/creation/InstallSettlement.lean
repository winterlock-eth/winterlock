import FlatV.InstallClean

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift Flat Flat.Storage
open _root_.Blanc.Lift.FlatSafeOwner.Init (settlement)
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {msg : Msg} {raw post : Devm} {pk : Nat}

/-- A forward walk only needs to reach a normal halt within its budget.
The constructor refinement supplies the returned code and storage. The
remaining gas covers the fixed 77-byte deposit. -/
theorem installs {cost : Nat} (image : msg.code = creation (args pk))
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (gas : cost + 15400 ≤ msg.gas)
    (run : Runs 0 (frame msg) (entry msg) (.ok raw)) (spent : msg.gas - raw.gasLeft ≤ cost) :
    ∃ post, processCreateMessage msg = .ok post ∧ Installed msg post pk ∧
      post.gasLeft = raw.gasLeft - 15400 ∧ msg.gas - (cost + 15400) ≤ post.gasLeft := by
  obtain ⟨after,exec,result,charged⟩ :=
    install image create fork zero run (raw_clean image fork run) (fun _ => by omega)
  exact ⟨after,exec,result,charged,by omega⟩

/-- Exact budget transfer, including an arbitrary caller reserve. Both directions
derive the constructor's code and storage result from the execution. -/
theorem creation_iff (image : msg.code = creation (args pk))
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (reserve : Nat) :
    (∃ post, processCreateMessage msg = .ok post ∧ Installed msg post pk ∧ reserve ≤ post.gasLeft) ↔
    (∃ raw, Runs 0 (frame msg) (entry msg) (.ok raw) ∧ reserve + 15400 ≤ raw.gasLeft) := by
  constructor
  · rintro ⟨d,exec,result,budget⟩
    obtain ⟨r,run,ok,enough⟩ := settlement msg d create fork zero exec result.clean
    obtain ⟨z,created,_,paid⟩ := install image create fork zero run ok (enough _)
    rw [exec] at created
    cases created
    have remaining := enough _ (constructor_frame image fork run).1.output
    exact ⟨r,run,by omega⟩
  · rintro ⟨r,run,gas⟩
    obtain ⟨d,exec,result,paid⟩ :=
      install image create fork zero run (raw_clean image fork run) (fun _ => by omega)
    exact ⟨d,exec,result,by omega⟩

end Blanc.Lift.Init.Member
