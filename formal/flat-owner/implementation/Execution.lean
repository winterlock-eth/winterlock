import FlatV.Calls
import FlatV.Forward
import Blanc.Lift.Sound
import Blanc.Lift.InvWalkWorld

/-! Specialize Blanc's lifting theorem to the implementation and the
delegate frame produced by the 45-byte proxy. The kernel checks the
certificate separately. This establishes the program on which to prove
the behavior of each method. -/

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift
open OwnerEvm.Proxy (Runs)

theorem code_size : code.size = FlatProxy.implementationSize := by decide +kernel

def body : FlatProxy.Body := ⟨code, code_size⟩

theorem of_check (checked : Cert.check code cert = true)
    {sevm : Sevm} {pre post : Devm} (image : sevm.code = code)
    (run : Exec 0 sevm pre (.ok post)) : SProg.Run prog sevm pre post := by
  refine (lift_sound_inM_staticcall (allowed := Xinst.isStaticcall)
    (Cert.checkedM_of_check checked) ⟨_, _, _, rfl, rfl, rfl, rfl⟩ image ?_
    cert_execs_staticcall run).mono StepIn.toRun
  intro x admitted
  cases x <;> simp_all only [Xinst.isStaticcall, Bool.false_eq_true]

end Blanc.Lift.FlatSafeOwner
