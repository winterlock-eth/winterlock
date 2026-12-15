import FlatV.InitStorage
import Local.Interop

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev prog := cert.prog
def internal := (List.range 27).filter (fun k => decide (k ∉ [0,1,2,9]))
theorem returns : NoHaltSet prog internal = true := by decide +kernel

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
