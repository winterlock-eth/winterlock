import FlatV.InitResult

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {s : Sevm} {b d : Devm}

private def plainInst : Ninst → Bool
  | .push _ _ => true
  | .reg (.dup _) | .reg (.swap _) | .reg (.log _) => true
  | .reg .byte | .reg .mod | .reg .calldataload | .reg .calldatasize
  | .reg .add | .reg .mul | .reg .sub | .reg .div | .reg .exp | .reg .and | .reg .or | .reg .not | .reg .shl | .reg .shr | .reg .eq |
    .reg .iszero | .reg .slt | .reg .gt | .reg .lt | .reg .address | .reg .chainid | .reg .timestamp | .reg .codesize |
    .reg .callvalue | .reg .codecopy | .reg .extcodehash | .reg .extcodesize | .reg .extcodecopy | .reg .keccak256 |
    .reg .mload | .reg .mstore | .reg .pop | .reg .sload | .reg .sstore => true
  | _ => false

def supported : SFunc → Bool
  | .branch f g => supported f && supported g
  | .branchTo f _ | .dest f | .callNext _ f => supported f
  | .last .return_ | .last .revert => true
  | .last _ | .pcAt _ _ => false
  | .next n f => plainInst n && supported f
  | _ => true

private theorem log_error {i : Fin 5} (h : Ninst.Run s b (.reg (.log i)) d) : b.error = d.error := by
  obtain ⟨_,run⟩ := of_run_reg h
  simp only [Rinst.run,Rinst.runCore] at run
  obtain ⟨⟨_,b1⟩,h1,r⟩ := Except.bind_eq_ok run
  obtain ⟨⟨_,b2⟩,h2,r⟩ := Except.bind_eq_ok r
  obtain ⟨⟨_,b3⟩,h3,r⟩ := Except.bind_eq_ok r
  obtain ⟨b4,h4,r⟩ := Except.bind_eq_ok r
  obtain ⟨_,_,r⟩ := Except.bind_eq_ok r
  obtain ⟨_,p1⟩ := Devm.pop_of_popToNat h1
  obtain ⟨_,p2⟩ := Devm.pop_of_popToNat h2
  obtain ⟨_,p3⟩ := Devm.pop_of_popN h3
  cases r
  exact Eq.trans p1.error (Eq.trans p2.error (Eq.trans p3.error (Devm.burn_of_chargeGas h4).error))

private theorem code_error {r : Rinst} (fork : CoveredFork s.benvStat.fork)
    (code : r = .extcodehash ∨ r = .extcodesize) (h : Ninst.Run s b (.reg r) d) : b.error = d.error := by
  obtain ⟨_,run⟩ := of_run_reg h
  rcases code with rfl | rfl <;>
    simp only [Rinst.run,Rinst.runCore,fork.shanghaiOnwards.rules_access,
      Devm.balReadAccount_of_bal_none fork.shanghaiOnwards.rules_bal_none] at run
  case' inl =>
    split at run
    swap
    · cases run
  all_goals
    obtain ⟨⟨_,b1⟩,h1,r⟩ := Except.bind_eq_ok run
    unfold Devm.popToAdr at h1
    have p1 := liftMach_error_of_ok h1
    split at r <;> obtain ⟨b2,h2,h3⟩ := Except.bind_eq_ok r <;>
      exact p1.symm.trans (Eq.trans (Devm.burn_of_chargeGas h2).error (Devm.push_of_push h3).error)

private theorem copy_error (fork : CoveredFork s.benvStat.fork)
    (h : Ninst.Run s b (.reg .extcodecopy) d) : b.error = d.error := by
  obtain ⟨_,run⟩ := of_run_reg h
  simp only [Rinst.run,Rinst.runCore,fork.shanghaiOnwards.rules_access,
    Devm.balReadAccount_of_bal_none fork.shanghaiOnwards.rules_bal_none] at run
  obtain ⟨⟨_,b1⟩,h1,r⟩ := Except.bind_eq_ok run
  unfold Devm.popToAdr at h1
  have p1 := liftMach_error_of_ok h1
  obtain ⟨⟨_,b2⟩,h2,r⟩ := Except.bind_eq_ok r
  obtain ⟨⟨_,b3⟩,h3,r⟩ := Except.bind_eq_ok r
  obtain ⟨⟨_,b4⟩,h4,r⟩ := Except.bind_eq_ok r
  obtain ⟨_,p2⟩ := Devm.pop_of_popToNat h2
  obtain ⟨_,p3⟩ := Devm.pop_of_popToNat h3
  obtain ⟨_,p4⟩ := Devm.pop_of_popToNat h4
  split at r
  · obtain ⟨b5,h5,h6⟩ := Except.bind_eq_ok r
    cases h6
    exact p1.symm.trans (p2.error.trans (p3.error.trans (p4.error.trans (Devm.burn_of_chargeGas h5).error)))
  · obtain ⟨b5,h5,h6⟩ := Except.bind_eq_ok r
    cases h6
    exact p1.symm.trans (p2.error.trans (p3.error.trans (p4.error.trans
      ((addAccessedAddress_error _ _).symm.trans (Devm.burn_of_chargeGas h5).error))))

private theorem plain_error {n : Ninst} (fork : CoveredFork s.benvStat.fork)
    (ok : plainInst n = true) (h : Ninst.Run s b n d) : b.error = d.error := by
  cases n with
  | push => exact (Devm.pushBurn_of_run (Ninst.run_push_eq h)).error
  | reg r =>
    cases r <;> try contradiction
    case log => exact log_error h
    case pop => exact (of_run_pop h).choose_spec.error
    case dup => exact (of_run_dup h).choose_spec.2.error
    case extcodehash => exact code_error fork (.inl rfl) h
    case extcodesize => exact code_error fork (.inr rfl) h
    case extcodecopy => exact copy_error fork h
    case mstore =>
      obtain ⟨x,y,p⟩ := of_run_mstore h
      rw [St.self (show b.stack = x :: y :: d.stack from p) rfl] at h
      obtain ⟨_,eq⟩ := ri_mstore h
      rw [eq]
      rfl
    case mload =>
      obtain ⟨x,_,tail,p,_⟩ := of_run_mload h
      rw [St.self (show b.stack = x :: tail from p) rfl] at h
      obtain ⟨_,rfl⟩ := ri_mload h
      rfl
    case codecopy =>
      obtain ⟨x,y,z,p,_⟩ := of_run_codecopy_mem h
      rw [St.self (show b.stack = x :: y :: z :: d.stack from p) rfl] at h
      obtain ⟨_,eq⟩ := ri_codecopy h
      rw [eq]
      rfl
    case keccak256 =>
      obtain ⟨x,y,_,tail,p,_⟩ := of_run_keccak256 h
      rw [St.self (show b.stack = x :: y :: tail from p) rfl] at h
      obtain ⟨_,rfl⟩ := ri_keccak h
      rfl
    case sstore =>
      obtain ⟨x,y,p⟩ := of_run_sstore h
      rw [St.self (show b.stack = x :: y :: d.stack from p) rfl] at h
      obtain ⟨_,eq⟩ := ri_sstore fork.shanghaiOnwards h
      rw [eq]
      unfold afterSstore
      split <;> rfl
    case sload =>
      obtain ⟨x,tail,p,_⟩ := of_run_sload h
      rw [St.self (show b.stack = x :: tail from p) rfl] at h
      obtain ⟨_,rfl⟩ := ri_sload fork.shanghaiOnwards h
      unfold afterSload
      split <;> rfl
    all_goals
      obtain ⟨_,run⟩ := of_run_reg h
      simp only [Rinst.run,Rinst.runCore] at run
    case swap =>
      obtain ⟨_,p,r⟩ := Except.bind_eq_ok run
      split at r <;> cases r
      exact (Devm.burn_of_chargeGas p).error
    case calldataload =>
      obtain ⟨⟨_,_⟩,p,r⟩ := Except.bind_eq_ok run
      obtain ⟨_,q,r⟩ := Except.bind_eq_ok r
      exact Eq.trans (Devm.pop_of_pop p).error
        (Eq.trans (Devm.burn_of_chargeGas q).error (Devm.push_of_push r).error)
    case exp =>
      obtain ⟨⟨_,_⟩,p,r⟩ := Except.bind_eq_ok run
      obtain ⟨⟨_,_⟩,q,r⟩ := Except.bind_eq_ok r
      exact Eq.trans (Devm.pop_of_pop p).error
        (Eq.trans (Devm.pop_of_pop q).error (Devm.pushBurn_of_run r).error)
    case' shl | shr | chainid =>
      split at run
      swap
      · cases run
    all_goals first
      | exact (Devm.pushBurn_of_pushItem run).error
      | exact (Devm.diffBurn_of_applyUnary run).choose_spec.error
      | exact (Devm.diffBurn_of_applyBinary run).choose_spec.choose_spec.error
  | _ => contradiction

private theorem exit_error {l : Linst} (ok : supported (.last l) = true)
    (h : Linst.Run s b l (.ok d)) : b.error = d.error := by
  cases l with
  | revert => exact (Linst.not_run_revert_ok h).elim
  | return_ =>
    simp only [Linst.Run,Linst.run] at h
    obtain ⟨⟨_,_⟩,h1,r⟩ := Except.bind_eq_ok h
    obtain ⟨⟨_,_⟩,h2,r⟩ := Except.bind_eq_ok r
    obtain ⟨_,h3,r⟩ := Except.bind_eq_ok r
    cases r
    obtain ⟨_,p1⟩ := Devm.pop_of_popToNat h1
    obtain ⟨_,p2⟩ := Devm.pop_of_popToNat h2
    exact Eq.trans p1.error (Eq.trans p2.error (Devm.burn_of_chargeGas h3).error)
  | _ => contradiction

variable {fs : List SFunc}

private theorem support (all_supported : fs.all supported = true) {k : Nat} {f : SFunc} (look : fs[k]? = some f) : supported f = true :=
  List.all_eq_true.mp all_supported f (List.mem_of_getElem? look)

private theorem unchanged (all_supported : fs.all supported = true) {f : SFunc} {o : Outcome} (fork : CoveredFork s.benvStat.fork)
    (ok : supported f = true) (run : SFunc.Run fs s b f o) : b.error = o.devm.error := by
  induction run with
  | zero _ pop _ ih => exact Eq.trans pop.error (ih (Bool.and_eq_true_iff.mp ok).1)
  | succ _ _ _ pop _ ih => exact Eq.trans pop.error (ih (Bool.and_eq_true_iff.mp ok).2)
  | toZero _ pop _ ih => exact Eq.trans pop.error (ih ok)
  | toSucc _ _ _ lookup pop _ ih | jump _ lookup pop _ ih | callHalt _ lookup pop _ ih =>
    exact Eq.trans pop.error (ih (support all_supported lookup))
  | last h => exact exit_error ok h
  | next step _ ih =>
    obtain ⟨n,f⟩ := Bool.and_eq_true_iff.mp ok
    exact (plain_error fork n step).trans (ih f)
  | dest burn _ ih => exact Eq.trans burn.error (ih ok)
  | ret _ pop => exact pop.error
  | callRet _ lookup pop _ _ ih tail =>
    exact Eq.trans pop.error ((ih (support all_supported lookup)).trans (tail ok))
  | pcAt => contradiction

/-- Executing these instructions preserves the entry error field. This
also covers the arithmetic and calldata operations in both verifiers. -/
theorem error_eq (all_supported : fs.all supported = true) (fork : CoveredFork s.benvStat.fork)
    (run : SProg.Run fs s b d) : d.error = b.error := by
  obtain ⟨_,lookup,r⟩ := run
  exact (unchanged all_supported fork (support all_supported lookup) r).symm

private theorem all_supported : prog.all supported = true := by decide +kernel

/-- All instructions on this creation image preserve the error field of the
entry frame. The raw execution need only succeed, with no settlement premise. -/
theorem raw_clean {msg : Msg} {args : Bytes}
    (image : msg.code = creation args) (fork : CoveredFork msg.benv.stat.fork)
    (run : OwnerEvm.Proxy.Runs 0 (frame msg) (entry msg) (.ok d)) : d.error = none := by
  exact error_eq all_supported fork (member_init (s := frame msg) image run.some)

end Blanc.Lift.Init.Member
