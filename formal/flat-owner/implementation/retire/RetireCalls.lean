import FlatV.FrameSkip
import FlatV.Dispatch
import FlatV.LogSilent

/-! The manager, row, digest and verifier paths may read arbitrary memory.
Their complete call graph can neither write storage nor exit successfully
without returning. Preserve the words underneath each checked call frame. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

def keeps : Ninst → Bool
  | .reg r => r != .sstore
  | .push _ _ | .exec .staticcall => true
  | _ => false

private def reads : SFunc → Bool
  | .branch f g => reads f && reads g
  | .branchTo f _ | .dest f | .callNext _ f | .pcAt _ f => reads f
  | .last l => l == .revert
  | .next n f => keeps n && reads f
  | _ => true

theorem fromState {a b : Devm} (h : a.state = b.state) : a.getStor = b.getStor := by
  funext k
  show (a.state.get k).stor = (b.state.get k).stor
  rw [h]

theorem keeps_step {s : Sevm} {b d : Devm} {n : Ninst}
    (fork : CoveredFork s.benvStat.fork) (h : keeps n = true)
    (step : Ninst.Run s b n d) : d.getStor = b.getStor := by
  cases n with
  | reg r =>
    obtain ⟨_, run⟩ := of_run_reg step
    exact (Rinst.preserves_stor (by simpa [keeps] using h : r ≠ .sstore) run).symm
  | push => exact fromState (Devm.pushBurn_of_run (Ninst.run_push_eq step)).state.symm
  | exec x =>
    cases x <;> try contradiction
    exact (Ninst.staticcall_inv_getStor_exact_noStateGas fork.rules_stateGas_none step).symm
  | _ => contradiction

private def helpers : List Nat :=
  [2, 3, 10, 11, 12, 13, 14, 15, 18, 24, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 61, 62, 63, 64, 65,
    66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 83, 89, 100, 105, 112, 113, 119, 122, 128, 130, 131, 135,
    138, 139, 140, 141, 142, 143, 147, 148, 149, 151, 153, 154, 155, 156, 157, 158, 159, 164, 165, 168,
    172, 174, 177, 178, 185, 186, 192, 194, 195, 198, 199, 200, 201, 203, 204, 205, 210, 211, 212]

private theorem closed : helpers.all (fun k => match prog[k]? with
    | some g => reads g && g.refs.all (· ∈ helpers)
    | none => false) = true := by decide +kernel

private def allCalls := 93 :: 92 :: 88 :: 121 :: 173 :: 6 :: 77 :: 160 :: 163 :: 166 :: helpers
private theorem returns : NoHaltSet prog allCalls = true := by decide +kernel

private def safe (f : SFunc) : Prop := reads f = true ∧ f.refs.all (· ∈ helpers) = true

private theorem helper {k : Nat} {f : SFunc} (mem : k ∈ helpers)
    (lookup : prog[k]? = some f) : safe f := by
  have h := List.all_eq_true.mp closed k mem
  rw [lookup] at h
  simpa only [safe, Bool.and_eq_true] using h

private theorem preserve {s : Sevm} {b : Devm} {f : SFunc} {o : Outcome}
    (fork : CoveredFork s.benvStat.fork) (ok : safe f)
    (run : SFunc.Run prog s b f o) : o.devm.getStor = b.getStor := by
  unfold safe at ok
  induction run with
  | zero _ pop _ ih | succ _ _ _ pop _ ih =>
    simp only [reads, SFunc.refs, List.all_append, Bool.and_eq_true] at ok
    first
    | exact (ih ⟨ok.1.1, ok.2.1⟩).trans (fromState pop.state.symm)
    | exact (ih ⟨ok.1.2, ok.2.2⟩).trans (fromState pop.state.symm)
  | toZero _ pop _ ih =>
    simp only [SFunc.refs, List.all_cons, Bool.and_eq_true] at ok
    exact (ih ⟨ok.1, ok.2.2⟩).trans (fromState pop.state.symm)
  | toSucc _ _ _ lookup pop _ ih | jump _ lookup pop _ ih | callHalt _ lookup pop _ ih =>
    simp only [SFunc.refs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (ih (helper ok.2.1 lookup)).trans (fromState pop.state.symm)
  | last h =>
    simp only [reads, beq_iff_eq] at ok
    rcases ok with ⟨rfl,_⟩
    exact (Linst.not_run_revert_ok h).elim
  | next step _ ih =>
    simp only [reads, Bool.and_eq_true] at ok
    exact (ih ⟨ok.1.2, ok.2⟩).trans (keeps_step fork ok.1.1 step)
  | dest burn _ ih => exact (ih ok).trans (fromState burn.state.symm)
  | ret _ pop => exact fromState pop.state.symm
  | callRet _ lookup pop _ _ ih tail =>
    simp only [SFunc.refs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (tail ⟨ok.1, ok.2.2⟩).trans
      ((ih (helper ok.2.1 lookup)).trans (fromState pop.state.symm))
  | pcAt step _ _ ih =>
    exact (ih ok).trans (keeps_step (n := .reg .pc) fork rfl step)

theorem enter {s : Sevm} {b : Devm} {S : List B256} {M : Mem} {G k : Nat}
    {dd : B256} {f g : SFunc} {r : Seg} (mem : k ∈ allCalls) (lookup : prog[k]? = some g)
    (run : SFunc.RunCut prog s [] (St b (dd :: S) M G) (.callNext k f) r) :
    ∃ G' D, SFunc.Run prog s (St b S M G') g (.returned D) ∧ SFunc.RunCut prog s [] D f r := by
  obtain ⟨G', ⟨d,h,c⟩ | ⟨d,h,_⟩⟩ := ric_call lookup run
  · exact ⟨G',d,h,c⟩
  have ok := List.all_eq_true.mp returns k mem
  rw [lookup] at ok
  simp only [Bool.and_eq_true] at ok
  exact (h.not_halted returns ok.1 ok.2 rfl).elim

theorem capture {s : Sevm} {b : Devm} {S : List B256} {M : Mem} {G k : Nat}
    {dd ρ : B256} {f g : SFunc} {r : Seg} {e : Entry}
    (fork : CoveredFork s.benvStat.fork) (mem : k ∈ helpers)
    (he : cert.entries[k]? = some e) (hg : prog[k]? = some g)
    (frame : FrameMatches ρ e.frame (S.take e.frame.length))
    (run : SFunc.RunCut prog s [] (St b (dd :: S) M G) (.callNext k f) r) :
    ∃ d Y G', d.getStor = b.getStor ∧ Y.length = e.rets ∧
        (∃ gas, SFunc.Run prog s (St b S M gas) g (.returned d)) ∧ d.stack = Y ++ S.drop e.frame.length ∧
        SFunc.RunCut prog s [] (St d (Y ++ S.drop e.frame.length) d.memory G') f r := by
  have mem' : k ∈ allCalls := by simp [allCalls,mem]
  obtain ⟨_, d, h, c⟩ := enter mem' hg run
  obtain ⟨Y, hY, len⟩ := h.entry_stack_below id cert_check fork he hg
      (List.take_append_drop _ _).symm frame
  rw [St.stack] at hY
  refine ⟨d,Y,d.gasLeft,preserve fork (helper mem hg) h,len,⟨_,h⟩,hY,?_⟩
  rwa [← St.self hY rfl]

/-- The helpers above and the retireGroup decoders cannot emit logs. -/
def silentEntries := 88 :: 121 :: 173 :: 163 :: 77 :: helpers

private theorem silentClosed : LogSilentSet prog silentEntries = true := by decide +kernel

theorem silentCall {s : Sevm} {b d : Devm} {M : Mem} {G k : Nat} {S : List B256} {f : SFunc}
    (mem : k ∈ silentEntries) (lookup : prog[k]? = some f)
    (run : SFunc.Run prog s (St b S M G) f (.returned d)) : d.logs = b.logs := by
  have ok := List.all_eq_true.mp silentClosed k mem
  rw [lookup] at ok
  have h := Bool.and_eq_true_iff.mp ok
  exact SFunc.Run.logs_of_logSilent_any silentClosed h.1 h.2 run

end Blanc.Lift.FlatSafeOwner
