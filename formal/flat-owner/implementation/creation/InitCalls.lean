import OwnerEvm.Walk
import OwnerEvm.ReturnWord
import FlatV.LogSilent
import FlatV.InitArgs

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev prog := cert.prog

/-- The subtree after `n` straight-line nodes. -/
def tail : Nat → SFunc → SFunc
  | 0, f => f
  | n+1, .next _ f | n+1, .dest f => tail n f
  | _, f => f

/-- Normalize words, resolve memory reads and stack updates in one hypothesis. -/
macro "settle " h:ident : tactic =>
  `(tactic| (
    try onorm at $h:ident
    try mem_simp at $h:ident
    try onorm at $h:ident
    try mem_simp at $h:ident
    try onorm at $h:ident
    try simp only [List.set] at $h:ident))

/- Split a long straight-line stretch at an instruction boundary. -/
open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic in
elab "cwalk " n:num " at " h:ident : tactic => do
  for _ in [:n.getNat] do
    unless ← OwnerEvm.Walk.stepTac h do throwError "expected another straight-line step"

/-- Every entry but the top one and the return path (12) returns to its caller or reverts. -/
def internal := (List.range 32).filter (fun k => decide (k ∉ [0,12]))
theorem returns : NoHaltSet prog internal = true := by decide +kernel

/-- The entries that cannot emit logs: all but the top, `_announce` and its joins. -/
def silentEntries := (List.range 32).filter (fun k => decide (k ∉ [0,1,2,3,12,17,19]))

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
