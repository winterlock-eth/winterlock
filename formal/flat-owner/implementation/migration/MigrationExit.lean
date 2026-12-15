import FlatV.MigrationKeep
import FlatV.MigrationProxy
import Blanc.Lift.ReturnDataBound

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {s : Sevm} {b d : Devm}

/-- Preserve the enclosing result independently of a verifier's returndata. -/
def SameExit (b d : Devm) := b.error = d.error ∧ b.output = d.output

theorem SameExit.trans {u : Devm} (a : SameExit b u) (c : SameExit u d) :
    SameExit b d := ⟨a.1.trans c.1,a.2.trans c.2⟩

private theorem regular {r : Rinst} (fork : CoveredFork s.benvStat.fork)
    (ok : r ≠ .balance) (h : Ninst.Run s b (.reg r) d) : SameExit b d := by
  obtain ⟨pc,run⟩ := of_run_reg h
  have out := ReturnDataBound.regular_output (pc := pc) (pre := b) r fork.rules_stateGas_none
  rw [run] at out
  refine ⟨?_,out⟩
  have err : Except.OkOn (Devm.ErrKeep b) (Rinst.runCore pc b s r) := by
    have keep : Devm.ErrKeep b b := rfl
    cases r
    case balance => contradiction
    case keccak256 => simp only [Rinst.runCore_keccak256_eq_reference]; err_walk b
    all_goals simp only [Rinst.runCore,fork.rules_stateGas_none]
    all_goals err_walk b
  exact Eq.symm (err d run)

private theorem extract {xl : Xlot} {e : Except (EvmError × Devm) XStep}
    (h : (XStep.ofExcept e).Run xl (.ok d)) : ∃ t, e = .ok t ∧ t.Run xl (.ok d) := by
  cases e with
  | error => simp [XStep.ofExcept,XStep.Run] at h
  | ok t => exact ⟨t,rfl,h⟩

private theorem call {xl : Xlot} {g ii is oi os : Nat} {a c : Adr}
    {code : ByteArray} {dp : Bool}
    (h : (genericCall.step s b g 0 s.currentTarget a c true true ii is oi os code dp).Run xl (.ok d)) :
    SameExit b d := by
  unfold genericCall.step at h
  dsimp only at h
  split at h
  · obtain ⟨_,eq,run⟩ := extract h
    obtain ⟨_,push,r⟩ := Except.bind_eq_ok eq
    cases r
    obtain ⟨_,eqd⟩ := run
    cases eqd
    have p := Devm.push_of_push push
    exact ⟨p.error,p.output⟩
  · obtain ⟨res,_,eq⟩ := h
    have err := Resume.run_call_errKeep (b.withReturnData []) oi os res
    have out := ReturnDataBound.call_resume_output (b.withReturnData []) oi os res
    rw [← eq] at out
    exact ⟨Eq.symm (err d eq.symm),out⟩

private theorem staticStep (fork : CoveredFork s.benvStat.fork)
    (h : Ninst.Run s b (.exec .staticcall) d) : SameExit b d := by
  obtain ⟨slot,_,pc,step⟩ := h
  have run : Xinst.Run s b .staticcall slot (.ok d) := by
    simpa only [Ninst.StepRun,Ninst.step_exec,XStep.run_toStep,Xinst.Run] using step
  simp only [Xinst.Run,Xinst.step,fork.rules_stateGas_none,fork.shanghaiOnwards.rules_access] at run
  obtain ⟨_,eq,h⟩ := extract run
  obtain ⟨⟨_,b1⟩,p1,r⟩ := Except.bind_eq_ok eq
  obtain ⟨⟨a,_⟩,p2,r⟩ := Except.bind_eq_ok r
  obtain ⟨⟨_,_⟩,p3,r⟩ := Except.bind_eq_ok r
  obtain ⟨⟨_,_⟩,p4,r⟩ := Except.bind_eq_ok r
  obtain ⟨⟨_,_⟩,p5,r⟩ := Except.bind_eq_ok r
  obtain ⟨⟨_,u⟩,p6,r⟩ := Except.bind_eq_ok r
  obtain ⟨_,gas,r⟩ := Except.bind_eq_ok r
  cases r
  have k := call h
  have x1 := Devm.pop_of_pop p1
  have x2 := Devm.popToAdr_machFrame b1
  dsimp only at p2
  rw [p2] at x2
  obtain ⟨_,x3⟩ := Devm.pop_of_popToNat p3
  obtain ⟨_,x4⟩ := Devm.pop_of_popToNat p4
  obtain ⟨_,x5⟩ := Devm.pop_of_popToNat p5
  obtain ⟨_,x6⟩ := Devm.pop_of_popToNat p6
  have paid := Devm.burn_of_chargeGas gas
  have same : SameExit u (s.benvStat.rules.accessDelegation (addAccessedAddress u a) a).2.2.2.2 := by
    unfold ForkRules.accessDelegation
    split
    · unfold GasSchedule.accessDelegation
      dsimp only
      split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  exact SameExit.trans ⟨x1.error,x1.output⟩ (SameExit.trans ⟨x2.error,x2.output⟩
    (SameExit.trans ⟨x3.error,x3.output⟩ (SameExit.trans ⟨x4.error,x4.output⟩
    (SameExit.trans ⟨x5.error,x5.output⟩ (SameExit.trans ⟨x6.error,x6.output⟩
    (same.trans (SameExit.trans ⟨paid.error,paid.output⟩ k)))))))

def tracked : Ninst → Bool
  | .reg r => r != .balance
  | .push _ _ | .exec .staticcall => true
  | _ => false

theorem sameStep {n : Ninst} (fork : CoveredFork s.benvStat.fork)
    (ok : tracked n = true) (h : Ninst.Run s b n d) : SameExit b d := by
  cases n with
  | reg r => exact regular fork (by simpa [tracked] using ok) h
  | push =>
    have p := Devm.pushBurn_of_run (Ninst.run_push_eq h)
    exact ⟨p.error,p.output⟩
  | exec x =>
    cases x <;> try contradiction
    exact staticStep fork h
  | _ => contradiction

end Blanc.Lift.FlatSafeOwner.Live.Migration
