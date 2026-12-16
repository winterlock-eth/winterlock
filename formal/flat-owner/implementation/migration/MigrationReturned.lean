import FlatV.MigrationExit
import FlatV.MigrationProxy

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b d : Devm} {f : SFunc}

private def covered : SFunc → Bool
  | .branch f g => covered f && covered g
  | .branchTo f _ | .dest f | .callNext _ f => covered f
  | .next n f => tracked n && covered f
  | .pcAt _ _ => false
  | _ => true

private theorem all_covered : prog.all covered = true := by decide +kernel

private theorem at_index {k : Nat} (look : prog[k]? = some f) : covered f = true :=
  List.all_eq_true.mp all_covered f (List.mem_of_getElem? look)

/-- Returning to another basic block cannot change output or the error
field. Halting with RETURN is deliberately outside this lemma. -/
private theorem returned {o : Outcome} (fork : CoveredFork s.benvStat.fork)
    (ok : covered f = true) (run : SFunc.Run prog s b f o) :
    ∀ d, o = .returned d → SameExit b d := by
  induction run with
  | zero _ pop _ ih =>
    exact fun d h => SameExit.trans ⟨pop.error,pop.output⟩ (ih (Bool.and_eq_true_iff.mp ok).1 d h)
  | succ _ _ _ pop _ ih =>
    exact fun d h => SameExit.trans ⟨pop.error,pop.output⟩ (ih (Bool.and_eq_true_iff.mp ok).2 d h)
  | toZero _ pop _ ih =>
    exact fun d h => SameExit.trans ⟨pop.error,pop.output⟩ (ih ok d h)
  | toSucc _ _ _ lookup pop _ ih | jump _ lookup pop _ ih =>
    exact fun d h => SameExit.trans ⟨pop.error,pop.output⟩ (ih (at_index lookup) d h)
  | last _ | callHalt => intro d h; cases h
  | next step _ ih =>
    obtain ⟨n,f⟩ := Bool.and_eq_true_iff.mp ok
    exact fun d h => (sameStep fork n step).trans (ih f d h)
  | dest burn _ ih =>
    exact fun d h => SameExit.trans ⟨burn.error,burn.output⟩ (ih ok d h)
  | ret _ pop =>
    intro d h
    cases h
    exact ⟨pop.error,pop.output⟩
  | callRet _ lookup pop _ _ ih tail =>
    exact fun d h => SameExit.trans ⟨pop.error,pop.output⟩
      ((ih (at_index lookup) _ rfl).trans (tail ok d h))
  | pcAt => contradiction

theorem helper_exit {k : Nat} (fork : CoveredFork s.benvStat.fork)
    (lookup : prog[k]? = some f) (run : SFunc.Run prog s b f (.returned d)) : SameExit b d :=
  returned fork (at_index lookup) run d rfl

end Blanc.Lift.FlatSafeOwner.Live.Migration
