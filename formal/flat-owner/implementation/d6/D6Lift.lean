import FlatV.D6Check
import FlatV.AdapterRun

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev prog : List SFunc := Cert.prog cert

theorem lifted {s : Sevm} {b d : Devm} (image : s.code = code)
    (run : Exec 0 s b (.ok d)) : SProg.Run prog s b d := by
  have allowed : ∀ f ∈ prog, f.execsSatisfy Xinst.isStaticcall = true :=
    List.all_eq_true.mp (show prog.all (fun f => f.execsSatisfy Xinst.isStaticcall) = true by
      decide +kernel)
  refine (lift_sound_inM_staticcall (allowed := Xinst.isStaticcall)
    (Cert.checkedM_of_check cert_check) ⟨_, _, _, rfl, rfl, rfl, rfl⟩ image ?_
    allowed run).mono StepIn.toRun
  intro x admitted
  cases x <;> simp_all only [Xinst.isStaticcall, Bool.false_eq_true]

end Blanc.Lift.D6Profile

#eval IO.FS.writeBinFile "d6.bin" Blanc.Lift.D6Profile.code
