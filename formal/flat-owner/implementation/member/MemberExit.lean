import FlatV.Lift
import FlatV.MigrationExit

/-! A successful run of the implementation keeps the error field it starts with. Every
instruction of the checked program is one `sameStep` covers (all register instructions but
BALANCE, the pushes, STATICCALL) or a halt; STOP and RETURN leave the field, and REVERT never
ends in success. A frame enters with no error, so its successful run settles cleanly: the
premise the proxy's relay needs (`FlatProxy.forward`). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Member
open Jaune Blanc Blanc.Lift OwnerEvm Migration
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {s : Sevm} {b d post : Devm}

private def exits : SFunc → Bool
  | .branch f g => exits f && exits g
  | .branchTo f _ | .dest f | .callNext _ f => exits f
  | .next n f => tracked n && exits f
  | .last .selfdestruct | .pcAt _ _ => false
  | _ => true

private theorem all_exits : prog.all exits = true := by decide +kernel

private theorem at_index {k : Nat} {f : SFunc} (look : prog[k]? = some f) : exits f = true :=
  List.all_eq_true.mp all_exits f (List.mem_of_getElem? look)

private theorem halt_error {l : Linst} (ok : exits (.last l) = true)
    (h : Linst.Run s b l (.ok d)) : b.error = d.error := by
  cases l with
  | stop =>
    simp only [Linst.Run, Linst.run, Except.ok.injEq] at h
    rw [h]
  | return_ =>
    simp only [Linst.Run, Linst.run] at h
    obtain ⟨⟨_, _⟩, h1, r⟩ := Except.bind_eq_ok h
    obtain ⟨⟨_, _⟩, h2, r⟩ := Except.bind_eq_ok r
    obtain ⟨_, h3, r⟩ := Except.bind_eq_ok r
    cases r
    obtain ⟨_, p1⟩ := Devm.pop_of_popToNat h1
    obtain ⟨_, p2⟩ := Devm.pop_of_popToNat h2
    exact Eq.trans p1.error (Eq.trans p2.error (Devm.burn_of_chargeGas h3).error)
  | revert => exact (Linst.not_run_revert_ok h).elim
  | selfdestruct => contradiction

private theorem kept {f : SFunc} {o : Outcome} (fork : CoveredFork s.benvStat.fork)
    (ok : exits f = true) (run : SFunc.Run prog s b f o) : b.error = o.devm.error := by
  induction run with
  | zero _ pop _ ih => exact Eq.trans pop.error (ih (Bool.and_eq_true_iff.mp ok).1)
  | succ _ _ _ pop _ ih => exact Eq.trans pop.error (ih (Bool.and_eq_true_iff.mp ok).2)
  | toZero _ pop _ ih => exact Eq.trans pop.error (ih ok)
  | toSucc _ _ _ lookup pop _ ih | jump _ lookup pop _ ih | callHalt _ lookup pop _ ih =>
    exact Eq.trans pop.error (ih (at_index lookup))
  | last h => exact halt_error ok h
  | next step _ ih =>
    obtain ⟨n, f⟩ := Bool.and_eq_true_iff.mp ok
    exact (sameStep fork n step).1.trans (ih f)
  | dest burn _ ih => exact Eq.trans burn.error (ih ok)
  | ret _ pop => exact pop.error
  | callRet _ lookup pop _ _ ih tail =>
    exact Eq.trans pop.error ((ih (at_index lookup)).trans (tail ok))
  | pcAt => contradiction

/-- A successful run of the implementation ends with the error field it started with. -/
theorem exit_error (image : s.code = code) (fork : CoveredFork s.benvStat.fork)
    (run : Exec 0 s b (.ok post)) : post.error = b.error := by
  obtain ⟨f, look, r⟩ := lifted image run
  exact (kept fork (at_index look) r).symm

end Blanc.Lift.FlatSafeOwner.Live.Member
