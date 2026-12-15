import FlatV.RowMemory
import Blanc.Lift.StepMemory

/-! The profile presence helper may touch accounts and expand memory, but it never writes bytes. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

private def readStep (n : Ninst) :=
  ninstMemKeeps n || n == .reg .extcodesize || n == .reg .extcodehash

private theorem readStep_keep {s : Sevm} {b d : Devm} {n : Ninst}
    (h : readStep n = true) (step : Ninst.Run s b n d) : MemKeep b d := by
  simp only [readStep,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (h | rfl) | rfl
  · exact ninstMemKeeps_run h step
  · exact .of_eq (run_extcodesize_memory step).symm
  · exact .of_eq (run_extcodehash_memory step).symm

private def memCalls : List Nat := [6,22,23,101]

private def readsMem : SFunc → Bool
  | .branch f g => readsMem f && readsMem g
  | .branchTo f _ | .dest f | .callNext _ f => readsMem f
  | .last _ => false
  | .next n f => readStep n && readsMem f
  | .pcAt _ _ => false
  | _ => true

private theorem memClosed : memCalls.all (fun k => match prog[k]? with
    | some g => readsMem g && g.refs.all (· ∈ memCalls)
    | none => false) = true := by decide +kernel

private def safeMem (f : SFunc) : Prop := readsMem f = true ∧ f.refs.all (· ∈ memCalls) = true

private theorem memHelper {k : Nat} {f : SFunc} (mem : k ∈ memCalls)
    (lookup : prog[k]? = some f) : safeMem f := by
  have h := List.all_eq_true.mp memClosed k mem
  rw [lookup] at h
  simpa only [safeMem, Bool.and_eq_true] using h

private theorem keepMemory {s : Sevm} {b : Devm} {f : SFunc} {o : Outcome}
    (ok : safeMem f)
    (run : SFunc.Run prog s b f o) : MemKeep b o.devm := by
  unfold safeMem at ok
  induction run with
  | zero _ pop _ ih | succ _ _ _ pop _ ih =>
    simp only [readsMem, SFunc.refs, List.all_append, Bool.and_eq_true] at ok
    first
    | exact (MemKeep.of_eq pop.memory).trans (ih ⟨ok.1.1, ok.2.1⟩)
    | exact (MemKeep.of_eq pop.memory).trans (ih ⟨ok.1.2, ok.2.2⟩)
  | toZero _ pop _ ih =>
    simp only [SFunc.refs, List.all_cons, Bool.and_eq_true] at ok
    exact (MemKeep.of_eq pop.memory).trans (ih ⟨ok.1, ok.2.2⟩)
  | toSucc _ _ _ lookup pop _ ih | jump _ lookup pop _ ih | callHalt _ lookup pop _ ih =>
    simp only [SFunc.refs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (MemKeep.of_eq pop.memory).trans (ih (memHelper ok.2.1 lookup))
  | last _ | pcAt _ _ _ _ => simp [readsMem] at ok
  | next step _ ih =>
    simp only [readsMem, Bool.and_eq_true] at ok
    exact (readStep_keep ok.1.1 step).trans (ih ⟨ok.1.2, ok.2⟩)
  | dest burn _ ih => exact (MemKeep.of_eq burn.memory).trans (ih ok)
  | ret _ pop => exact MemKeep.of_eq pop.memory
  | callRet _ lookup pop _ _ ih tail =>
    simp only [readsMem, SFunc.refs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (MemKeep.of_eq pop.memory).trans ((ih (memHelper ok.2.1 lookup)).trans (tail ⟨ok.1, ok.2.2⟩))

theorem presence_memory {s : Sevm} {b d : Devm}
    (run : SFunc.Run prog s b t_14bd_c101 (.returned d)) : MemKeep b d :=
  keepMemory (memHelper (k := 101) (by decide) rfl) run

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.presence_memory
