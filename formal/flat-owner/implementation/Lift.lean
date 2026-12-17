import FlatV.Check
import FlatV.Execution

/-! No assumption that the generator was sound. The generated kernel proofs
establish Cert.check. The separate runtime comparison ties code to Forge. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift
open OwnerEvm.Proxy (Runs)

theorem jumps_ok : Cert.jumpsOk code cert = true := Cert.jumpsOk_of_rangeOk cert_rangeOk

theorem lifted {sevm : Sevm} {pre post : Devm} (image : sevm.code = code)
    (run : Exec 0 sevm pre (.ok post)) : SProg.Run prog sevm pre post :=
  of_check cert_check image run

open FlatProxy

/-- A clean execution of this exact implementation in the proxy's delegated
frame both runs the checked program and yields a matching successful proxy
execution. The next obligation is to interpret this program's state changes. -/
theorem member_run {s : Sevm} {b raw : Devm} {g : Nat} {key : B256}
    (image : s.code = runtime key) (target : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    SProg.Run prog (initSevm (child body s b g)) (initDevm (child body s b g)) raw ∧
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧
      post.state = raw.state ∧ post.error = none := by
  refine ⟨lifted rfl run.some, ?_⟩
  obtain ⟨post,exec,output,state,err,_⟩ := forward (body := body) (ok := true) (raw := raw)
    image target fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  exact ⟨post,exec,output,state,err⟩

end Blanc.Lift.FlatSafeOwner

#print axioms Blanc.Lift.FlatSafeOwner.code_size
#print axioms Blanc.Lift.FlatSafeOwner.cert_execs_staticcall
#print axioms Blanc.Lift.FlatSafeOwner.cert_check
#print axioms Blanc.Lift.FlatSafeOwner.jumps_ok
#print axioms Blanc.Lift.FlatSafeOwner.lifted
#print axioms Blanc.Lift.FlatSafeOwner.member_run
#eval IO.FS.writeBinFile "implementation.bin" Blanc.Lift.FlatSafeOwner.code
