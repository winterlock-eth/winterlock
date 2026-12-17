import FlatV.Dispatch
import FlatV.LogSilent

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Entries that may emit a log: the dispatcher, the bodies of `configure`, `edit`,
`retireGroup` and `reset` with their joins and wrappers, `_install` and `_begin`. -/
def emitting : List Nat :=
  [0, 4, 5, 6, 7, 8, 19, 20, 21, 22, 87, 93, 107, 109, 124, 136, 187, 207, 216, 220, 232, 233]

/-- Every other entry: the non-emitting calls shared by edit, configuration, group
retirement and reset. The group and row writers may change storage. -/
def silentEntries : List Nat :=
  [1,2,3,9,10,11,12,13,14,15,16,17,18,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,
   47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,
   82,83,84,85,86,88,89,90,91,92,94,95,96,97,98,99,100,101,102,103,104,105,106,108,110,111,112,113,114,115,
   116,117,118,119,120,121,122,123,125,126,127,128,129,130,131,132,133,134,135,137,138,139,140,141,142,143,
   144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,
   170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,188,189,190,191,192,193,194,195,196,
   197,198,199,200,201,202,203,204,205,206,208,209,210,211,212,213,214,215,217,218,219,221,222,223,224,225,
   226,227,228,229,230,231,234,235,236,237]

theorem silent_complement : silentEntries = (List.range 238).filter (· ∉ emitting) := by decide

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
