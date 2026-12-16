import FlatV.EnrollmentValid
import FlatV.EditCalls

/-! `_valid(next)` (entry 171): retire's `enrollment_valid_frame`, with the world state kept. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private def validEntries : List Nat :=
  [2, 3, 11, 14, 15, 18, 29, 45, 46, 47, 48, 49, 50, 51, 73, 74, 76, 83, 88, 112, 120, 130, 131, 138, 144,
   145, 159, 163, 164, 171, 181, 182, 186, 194]

private theorem valid_silent : SilentSet prog validEntries = true := by decide +kernel

/-- Entry 171 writes no world state. -/
theorem valid_state {S' : List B256}
    (run : SFunc.Run prog s (St b S' M G) t_2644_c171 (.returned d)) : d.state = b.state := by
  have ok := List.all_eq_true.mp valid_silent 171 (by decide)
  rw [show prog[171]? = some t_2644_c171 from rfl] at ok
  have h := Bool.and_eq_true_iff.mp ok
  exact SFunc.Run.state_of_silent valid_silent h.1 h.2 run

end Blanc.Lift.FlatSafeOwner.Edit
