import FlatV.Dispatch
import FlatV.LogSilent

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- The non-emitting calls shared by edit, configuration, group retirement
and reset. The group and profile writers may change storage. -/
def silentEntries : List Nat :=
  [4,5,6,7,8,12,17,18,19,20,21,22,23,26,27,28,29,30,31,32,33,34,35,36,37,38,
   39,40,41,52,54,59,63,68,70,71,74,88,89,91,92,94,95,97,99,101,102,103,105,
   106,107,114,115,117,119,120,122,123,131,132,133,134,135,138,139,140,141,142,
   144,148,150,151,155]

private theorem closed : LogSilentSet prog silentEntries = true := by decide +kernel

/-- Includes any STATICCALL descendants of the verifier. -/
theorem silentCall {s : Sevm} {b d : Devm} {M : Mem} {G k : Nat} {S : List B256} {f : SFunc}
    (mem : k ∈ silentEntries) (lookup : prog[k]? = some f)
    (run : SFunc.Run prog s (St b S M G) f (.returned d)) : d.logs = b.logs := by
  have ok := List.all_eq_true.mp closed k mem
  rw [lookup] at ok
  have h := Bool.and_eq_true_iff.mp ok
  exact SFunc.Run.logs_of_logSilent_any closed h.1 h.2 run

end Blanc.Lift.FlatSafeOwner.Edit
