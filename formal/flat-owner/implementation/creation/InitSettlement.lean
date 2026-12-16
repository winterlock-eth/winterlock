import FlatV.InitDeposit

namespace Blanc.Lift.FlatSafeOwner.Init
open Jaune Blanc Blanc.Lift
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem affordable {rules : ForkRules} {pre post : Devm}
    (legacy : rules.stateGas = none)
    (paid : processCreateMessage.chargeCodeGas rules pre = .ok post)
    {key : B256} (out : pre.output = (FlatProxy.runtime key).toList) : 15400 ≤ pre.gasLeft := by
  have size : pre.output.length = 77 := by
    rw [out,← ByteArray.size_eq_length_toList,FlatProxy.runtime_len]
  have first : pre.output.head? ≠ some 0xEF := by
    rw [out]
    exact runtime_head key
  unfold processCreateMessage.chargeCodeGas at paid
  rw [legacy] at paid
  dsimp only at paid
  split at paid
  · rename_i tail bytes
    exact (first (by rw [bytes]; rfl)).elim
  obtain ⟨_,charge,_⟩ := Except.bind_eq_ok paid
  rw [chargeGas_def,size] at charge
  by_contra insufficient
  have sub : safeSub pre.gasLeft (77 * gasCodeDeposit) = none :=
    ite_eq_right insufficient
  rw [sub] at charge
  cases charge

/-- Settlement of a successful zero-value creation exposes the actual
constructor execution. Once it returns a member's code, the 77-byte deposit
charge implies at least 15,400 gas remained in the frame. -/
theorem settlement (msg : Msg) (post : Devm)
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (success : processCreateMessage msg = .ok post)
    (clean : post.error = none) :
    ∃ raw, Runs 0 (initSevm (processCreateMessage.msg msg)) (initDevm (processCreateMessage.msg msg))
      (.ok raw) ∧ raw.error = none ∧
      (∀ key, raw.output = (FlatProxy.runtime key).toList → 15400 ≤ raw.gasLeft) := by
  let m := processCreateMessage.msg msg
  have transfer := Msg.benvAfterTransfer_of_value_zero (msg := m) zero
  have enter : (Frame.ofCreate msg).enter = .run (initEvm m) := by
    unfold Frame.enter Frame.ofCreate
    rw [transfer]
    unfold executeCode.enter
    simp only [Msg.withBenv,processCreateMessage.msg,m,create]
  have frame : ProcessCreateMessage msg (some ⟨initEvm m,exec (initEvm m)⟩) (.ok post) := by
    unfold ProcessCreateMessage RunFrame
    rw [enter]
    unfold processCreateMessage runFrame at success
    rw [enter] at success
    exact ⟨_,rfl,success.symm⟩
  obtain ⟨inner,_,proc,err,paid,_⟩ :=
    ProcessCreateMessage.ok_charge_of_clean frame (by rw [clean]; rfl)
  obtain ⟨raw,hexec,ok,_,out⟩ := Blanc.MessageExecution.processMessage_clean_rawPost proc err
  have settle := (RunFrame.some_inv proc).2
  rw [hexec] at settle
  simp only [Frame.settle,Frame.settleMsg,Frame.ofCall,Bool.false_eq_true,↓reduceIte,
    processMessage.settle,executeCode.handleErrorWith_ok,Except.bind_ok,ok,
    Option.isSome_none,Except.ok.injEq] at settle
  refine ⟨raw,(exec_iff_exec_eq _ _ _ _).mpr hexec,ok,?_⟩
  intro key image
  have enough := affordable fork.rules_stateGas_none paid (out.trans image)
  rw [settle] at enough
  exact enough

end Blanc.Lift.FlatSafeOwner.Init
