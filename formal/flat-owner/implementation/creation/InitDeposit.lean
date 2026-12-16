import FlatV.Forward

/-! CREATE settlement for the flat member. As in OwnerEvm.ProxyCreation,
the frame runs at zero value. Its execution and output are explicit premises.
The member's 77-byte code is the proxy to the flat implementation followed by
its genesis key. -/
namespace Blanc.Lift.FlatSafeOwner.Init
open Jaune Blanc Blanc.Lift
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem empty_storage (msg : Msg) :
    (initDevm (processCreateMessage.msg msg)).getStor msg.currentTarget = .empty := by
  change ((processCreateMessage.msg msg).benv.state.get msg.currentTarget).stor = _
  dsimp only [processCreateMessage.msg, Msg.withBenv, Benv.setStor, addCreatedAccount,
    Benv.incrNonce, Benv.clearStorageWritesIfEmpty]
  rw [State.incrNonce_get_stor]
  unfold State.setStor
  split <;> simp only [State.get_setPresent_self, State.get_set_self, ite_self]

/-- The first byte of a member's code is 0x36, never the EIP-3541 prefix 0xEF. -/
theorem runtime_head (key : B256) : (FlatProxy.runtime key).toList.head? ≠ some 0xEF := by
  rw [ByteArray.toList_eq_toList_data,FlatProxy.runtime_bytes]
  have : FlatProxy.proxy.data.toList = 0x36 :: FlatProxy.proxy.data.toList.tail := by decide +kernel
  rw [this]
  simp only [List.cons_append,List.head?_cons,ne_eq,Option.some.injEq]
  decide

/-- The member's code costs 15,400 gas (77 bytes at 200) to deposit after a
clean constructor return. Settlement preserves all constructor storage. -/
theorem deposit (msg : Msg) (raw : Devm)
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0)
    (run : Runs 0 (initSevm (processCreateMessage.msg msg)) (initDevm (processCreateMessage.msg msg))
      (.ok raw))
    (err : raw.error = none) {key : B256} (output : raw.output = (FlatProxy.runtime key).toList)
    (enough : 15400 ≤ raw.gasLeft) :
    ∃ post, processCreateMessage msg = .ok post ∧ post.error = none ∧
      post.getCode msg.currentTarget = FlatProxy.runtime key ∧ post.getStor = raw.getStor ∧
      post.gasLeft = raw.gasLeft - 15400 ∧ post.logs = raw.logs := by
  have hexec : exec (initEvm (processCreateMessage.msg msg)) = .ok raw :=
    (exec_iff_exec_eq _ _ _ _).mp run
  have z : (processCreateMessage.msg msg).value = 0 := zero
  let touched := raw.recordTouch msg.benv.stat.rules true msg.currentTarget
  have out : touched.output = (FlatProxy.runtime key).toList := output
  have len : touched.output.length = 77 := by
    rw [out,← ByteArray.size_eq_length_toList,FlatProxy.runtime_len]
  have per : touched.output.head? ≠ some 0xEF := by
    rw [out]
    exact runtime_head key
  have max : touched.output.length ≤ msg.benv.stat.rules.code.maxCodeSize := by
    have cap : msg.benv.stat.rules.code.maxCodeSize = 24576 :=
      fork.cases (motive := fun f => (Fork.ruleSet f).code.maxCodeSize = 24576) rfl rfl rfl rfl
    rw [len,cap]
    decide
  have charge := processCreateMessage.chargeCodeGas_legacy_eq_ok (rules := msg.benv.stat.rules)
    (d := touched) fork.rules_stateGas_none per (by rw [len]; exact enough) max
  have deploy : processCreateMessage msg = .ok (liftCreatePost msg.currentTarget touched) :=
    processCreateMessage_ok_touch_of_exec_and_charge msg (Msg.benvAfterTransfer_of_value_zero z)
      create hexec err charge
  obtain ⟨clean,gas,acct,away⟩ := liftCreatePost_facts msg.currentTarget touched
  rw [out,ByteArray.toList_eq_toList_data] at acct
  refine ⟨_,deploy,clean.trans err,?_,?_,?_⟩
  · unfold Devm.getCode Devm.getAcct
    rw [acct,Acct.clearIfEmpty_code]
  · funext a
    unfold Devm.getStor Devm.getAcct
    by_cases hit : a = msg.currentTarget
    · have ne : ¬ ({ touched.state.get msg.currentTarget with code := FlatProxy.runtime key } : Acct).Empty :=
        fun h => (by rw [FlatProxy.runtime_len]; decide : (FlatProxy.runtime key).size ≠ 0) h.1
      rw [hit,acct,Acct.clearIfEmpty_stor,ite_eq_right ne]
      rfl
    rw [away a hit]
    rfl
  refine ⟨?_,?_⟩
  · rw [gas,len]
    rfl
  · unfold touched
    rw [Devm.recordTouch_of_not_touchedSweep fork.shanghaiOnwards.rules_touchedSweep]
    rfl

end Blanc.Lift.FlatSafeOwner.Init
