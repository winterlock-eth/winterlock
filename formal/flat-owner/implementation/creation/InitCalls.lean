import FlatV.LogSilent
import FlatV.EditPack
import FlatV.EditUpdate
import FlatV.Registration
import Local.Interop

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev prog := cert.prog
def internal := (List.range 27).filter (fun k => decide (k ∉ [0,1,2,9]))
theorem returns : NoHaltSet prog internal = true := by decide +kernel

/-- The profile check, bootstrap fact and group update cannot emit logs. -/
def silentEntries := [3,4,5,8,12,15,18,20,21,25]

private theorem closed : LogSilentSet prog silentEntries = true := by decide +kernel

theorem silent {s : Sevm} {b d : Devm} {M : Mem} {G k : Nat} {S : List B256} {f : SFunc}
    (mem : k ∈ silentEntries) (lookup : prog[k]? = some f)
    (run : SFunc.Run prog s (St b S M G) f (.returned d)) : d.logs = b.logs := by
  have ok := List.all_eq_true.mp closed k mem
  rw [lookup] at ok
  have h := Bool.and_eq_true_iff.mp ok
  exact SFunc.Run.logs_of_logSilent_any closed h.1 h.2 run

theorem call {s : Sevm} {b : Devm} {M : Mem} {S : List B256} {G k : Nat}
    {dd : B256} {f g : SFunc} {r : Seg} (ok : k ∈ internal) (lookup : prog[k]? = some g)
    (run : SFunc.RunCut prog s [] (St b (dd :: S) M G) (.callNext k f) r) :
    ∃ G' D, SFunc.Run prog s (St b S M G') g (.returned D) ∧ SFunc.RunCut prog s [] D f r := by
  obtain ⟨G', ⟨d,h,c⟩ | ⟨d,h,_⟩⟩ := ric_call lookup run
  · exact ⟨G',d,h,c⟩
  have hf := List.all_eq_true.mp returns k ok
  rw [lookup] at hf
  simp only [Bool.and_eq_true] at hf
  exact (h.not_halted returns hf.1 hf.2 rfl).elim

end Blanc.Lift.Init.Member
