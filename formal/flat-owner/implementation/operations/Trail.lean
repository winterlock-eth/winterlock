import FlatV.Routes

/-! Storage witnesses for the checked paths. A marker records a real
returning call at its entry storage. The body is traversed recursively,
so stores inside calls are included. Other steps preserve all storage. -/
namespace Blanc.Lift.FlatSafeOwner.Routes
open Jaune Blanc Blanc.Lift OwnerEvm Event
set_option autoImplicit false

inductive Trail (s : Sevm) : Devm → Devm → List Event → Prop
  | skip {a b : Devm} : b.getStor = a.getStor → Trail s a b []
  | store {a b : Devm} : Ninst.Run s a (.reg .sstore) b → Trail s a b [write]
  | call {a b : Devm} {k : Nat} {f : SFunc} :
    prog[k]? = some f → SFunc.Run prog s a f (.returned b) → Trail s a a (mark k)
  | join {a b c : Devm} {x y : List Event} :
    Trail s a b x → Trail s b c y → Trail s a c (x ++ y)

variable {s : Sevm} {b d : Devm} {x : List Event}

theorem Trail.before {a : Devm} (t : Trail s b d x) (eq : b.getStor = a.getStor) :
    Trail s a d x := Trail.join (.skip eq) t

theorem Trail.readOnly (t : Trail s b d x) (none : write ∉ x) : d.getStor = b.getStor := by
  induction t with
  | skip h => exact h
  | store => simp at none
  | call => rfl
  | join _ _ i j =>
    simp only [List.mem_append, not_or] at none
    exact (j none.2).trans (i none.1)

private theorem last_step {l : Linst} (ok : safe (.last l) = true)
    (run : Linst.Run s b l (.ok d)) : [] ∈ scan (.last l) ∧ d.getStor = b.getStor := by
  cases l with
  | revert => exact (Linst.not_run_revert_ok run).elim
  | selfdestruct => contradiction
  | stop =>
    simp only [Linst.Run, Linst.run] at run
    cases run
    exact ⟨by simp [scan],rfl⟩
  | return_ =>
    refine ⟨by simp [scan],?_⟩
    match h : b.stack with
    | [] | [_] =>
      rw [St.self h rfl] at run
      simp only [Linst.Run,Linst.run] at run
      contradiction
    | _ :: _ :: _ =>
      rw [St.self h rfl] at run
      exact funext (ri_return run).2.1

theorem trace {f : SFunc} {o : Outcome} (fork : CoveredFork s.benvStat.fork)
    (ok : safe f = true) (run : SFunc.Run prog s b f o) :
    ∃ x ∈ scan f, Trail s b o.devm x := by
  induction run with
  | zero _ pop _ ih =>
    obtain ⟨x,h,t⟩ := ih (Bool.and_eq_true_iff.mp ok).1
    exact ⟨x,List.mem_append_left _ h,t.before (fromState pop.state.symm)⟩
  | succ _ _ _ pop _ ih =>
    obtain ⟨x,h,t⟩ := ih (Bool.and_eq_true_iff.mp ok).2
    exact ⟨x,List.mem_append_right _ h,t.before (fromState pop.state.symm)⟩
  | toZero _ pop _ ih =>
    obtain ⟨x,h,t⟩ := ih ok
    exact ⟨x,List.mem_append_left _ h,t.before (fromState pop.state.symm)⟩
  | toSucc _ _ _ lookup pop _ ih =>
    obtain ⟨x,h,t⟩ := ih (entry lookup).1
    exact ⟨x,List.mem_append_right _ ((entry lookup).2 x h),t.before (fromState pop.state.symm)⟩
  | jump _ lookup pop _ ih =>
    obtain ⟨x,h,t⟩ := ih (entry lookup).1
    exact ⟨x,(entry lookup).2 x h,t.before (fromState pop.state.symm)⟩
  | last h =>
    obtain ⟨mem,eq⟩ := last_step ok h
    exact ⟨[],mem,.skip eq⟩
  | @next a c n f o step _ ih =>
    simp only [safe, Bool.and_eq_true] at ok
    obtain ⟨x,h,t⟩ := ih ok.2
    by_cases w : isStore n = true
    · have eq : n = .reg .sstore := by
        cases n with
        | reg r => cases r <;> first | rfl | contradiction
        | _ => contradiction
      subst n
      exact ⟨write :: x,List.mem_map.mpr ⟨x,h,rfl⟩,Trail.join (.store step) t⟩
    · have keep : keeps n = true := (Bool.or_eq_true_iff.mp ok.1).resolve_left w
      exact ⟨x,by simpa only [scan,ite_eq_right w] using h,t.before (keeps_step fork keep step)⟩
  | dest burn _ ih =>
    obtain ⟨x,h,t⟩ := ih ok
    exact ⟨x,h,t.before (fromState burn.state.symm)⟩
  | ret _ pop => exact ⟨[],by simp [scan],.skip (fromState pop.state.symm)⟩
  | callHalt _ lookup _ h _ => exact (noEarlyExit ok lookup h).elim
  | callRet _ lookup pop call _ ih tail =>
    obtain ⟨x,h,t⟩ := ih (entry lookup).1
    obtain ⟨y,j,u⟩ := tail (Bool.and_eq_true_iff.mp ok).2
    exact ⟨_,List.mem_flatMap.mpr ⟨x,(entry lookup).2 x h,List.mem_map.mpr ⟨y,j,rfl⟩⟩,
      (Trail.join (.call lookup call) (t.join u)).before (fromState pop.state.symm)⟩
  | pcAt step _ _ ih =>
    obtain ⟨x,h,t⟩ := ih ok
    exact ⟨x,h,t.before (keeps_step (n := .reg .pc) fork rfl step)⟩

end Blanc.Lift.FlatSafeOwner.Routes
