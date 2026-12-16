import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000

/- A read can extend the logical size of memory. All existing bytes, including
the free pointer, must be preserved. Ignore stores only if the rest of the
branch cannot return successfully (the compiler builds revert data there). -/
private def clean : SFunc → Bool
  | .branch f g => clean f && clean g
  | .branchTo f _ | .dest f | .callNext _ f => clean f
  | .last l => l == .revert
  | .next n f => (ninstMemKeeps n || f.noOk) && clean f
  | .pcAt _ _ => false
  | _ => true

private def closed (ks : List Nat) := ks.all (fun k => match prog[k]? with
  | some g => clean g && g.refs.all (· ∈ ks)
  | none => false)

private theorem entry {ks : List Nat} {k : Nat} {f : SFunc} (ok : closed ks = true)
    (mem : k ∈ ks) (lookup : prog[k]? = some f) :
    clean f = true ∧ f.refs.all (· ∈ ks) = true := by
  have h := List.all_eq_true.mp ok k mem
  rw [lookup] at h
  exact Bool.and_eq_true_iff.mp h

private theorem preserve {s : Sevm} {b : Devm} {f : SFunc} {o : Outcome} {ks : List Nat}
    (checked : closed ks = true) (ok : clean f = true ∧ f.refs.all (· ∈ ks) = true)
    (run : SFunc.Run prog s b f o) : MemKeep b o.devm := by
  induction run with
  | zero _ pop _ ih | succ _ _ _ pop _ ih =>
    simp only [clean, SFunc.refs, List.all_append, Bool.and_eq_true] at ok
    apply (MemKeep.of_eq pop.memory).trans
    first
    | exact ih ⟨ok.1.1, ok.2.1⟩
    | exact ih ⟨ok.1.2, ok.2.2⟩
  | toZero _ pop _ ih =>
    simp only [SFunc.refs, List.all_cons, Bool.and_eq_true] at ok
    exact (MemKeep.of_eq pop.memory).trans (ih ⟨ok.1, ok.2.2⟩)
  | toSucc _ _ _ lookup pop _ ih | jump _ lookup pop _ ih | callHalt _ lookup pop _ ih =>
    simp only [SFunc.refs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (MemKeep.of_eq pop.memory).trans (ih (entry checked ok.2.1 lookup))
  | last h =>
    simp only [clean, beq_iff_eq] at ok
    rcases ok with ⟨rfl,_⟩
    exact (Linst.not_run_revert_ok h).elim
  | next step tail ih =>
    simp only [clean, Bool.and_eq_true, Bool.or_eq_true] at ok
    rcases ok with ⟨⟨keep | bad,next⟩,refs⟩
    · exact (ninstMemKeeps_run keep step).trans (ih ⟨next,refs⟩)
    · exact (SFunc.RunCutP.false_of_noOk (SFunc.Run.cut tail) bad).elim
  | dest burn _ ih => exact (MemKeep.of_eq burn.memory).trans (ih ok)
  | ret _ pop => exact MemKeep.of_eq pop.memory
  | callRet _ lookup pop _ _ ih tail =>
    simp only [SFunc.refs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (MemKeep.of_eq pop.memory).trans
      ((ih (entry checked ok.2.1 lookup)).trans (tail ⟨ok.1, ok.2.2⟩))
  | pcAt => exact (Bool.false_ne_true ok.1).elim

private def helpers := [3, 38, 39, 40, 41, 42, 43, 44, 76, 144, 145, 169, 181, 182]
private theorem helpers_checked : closed helpers = true := by decide +kernel

theorem allowed_memory {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {S : List B256}
    {x y z u v tag : B256} (space : Room M f n)
    (run : SFunc.Run prog s (St b (x :: y :: z :: u :: v :: tag :: S) M G)
      t_230c_c169 (.returned d)) : Room d.memory f n ∧ Keeps M d.memory f := by
  obtain ⟨eq,le⟩ := preserve helpers_checked (entry (k := 169) helpers_checked (by decide) rfl) run
  change d.memory.data = M.data at eq
  change M.size ≤ d.memory.size at le
  obtain ⟨wf,fp,lo,hi⟩ := space
  refine ⟨⟨?_,?_,lo,hi⟩,?_⟩
  · unfold Mem.Wf
    rw [eq]
    exact le_trans wf le
  · unfold Mem.read
    rw [eq]
    exact fp
  · intro i _ _
    unfold mword Mem.read
    rw [eq]

private theorem helpers_silent : SilentSet prog helpers = true := by decide +kernel

/-- Entry 169 writes no world state: no SSTORE, no external call. -/
theorem allowed_state {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}
    (run : SFunc.Run prog s (St b S M G) t_230c_c169 (.returned d)) : d.state = b.state := by
  have ok := List.all_eq_true.mp helpers_silent 169 (by decide)
  rw [show prog[169]? = some t_230c_c169 from rfl] at ok
  have h := Bool.and_eq_true_iff.mp ok
  exact SFunc.Run.state_of_silent helpers_silent h.1 h.2 run

end Blanc.Lift.FlatSafeOwner.Edit
