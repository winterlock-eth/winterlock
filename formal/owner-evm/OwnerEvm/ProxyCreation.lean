import OwnerEvm.ProxyRuntime
import Blanc.CommonProofs.Walk

/-! The 128-byte init code of AdminOwnerDeployment.initCode. -/
namespace OwnerEvm.Proxy

open Jaune Blanc Blanc.Lift

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Two full-width pushes, including any leading zeroes, then copy and return. -/
def creation (w k : B256) : ByteArray :=
  ⟨⟨[0x7f] ++ w.toBytes ++ [0x60, 0, 0x55, 0x7f] ++ k.toBytes ++
    [0x60, 1, 0x55, 0x60, 0x2d, 0x80, 0x60, 0x53, 0x60, 0, 0x39, 0x60, 0, 0xf3] ++ runtime.toList⟩⟩

def adminWord (v : Adr) : B256 := Bytes.toB256 (v.toBytes ++ List.replicate 12 0)

theorem adminWord_bytes (v : Adr) :
    (adminWord v).toBytes = v.toBytes ++ List.replicate 12 0 :=
  Bytes.toBytes_toB256_of_length rfl

/-- The same input as contracts/script/CheckSignerProxy.s.sol. check-proofs.py
compares this literal to that script's complete result, including the runtime. -/
def deploymentVector : ByteArray := ⟨#[
  0x7f, 0x06, 0x52, 0x59, 0xc4, 0x79, 0x9a, 0x41, 0x50, 0x65, 0x18, 0x4b, 0x1e, 0x4d, 0x62, 0x25,
  0x17, 0x85, 0x9a, 0x2a, 0xdf, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x60, 0x00, 0x55, 0x7f, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a,
  0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a,
  0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x60, 0x01, 0x55, 0x60, 0x2d, 0x80, 0x60, 0x53, 0x60, 0x00, 0x39,
  0x60, 0x00, 0xf3, 0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73, 0xe8, 0x4a, 0xfa,
  0x72, 0x09, 0xad, 0xe3, 0x75, 0xd3, 0x4b, 0x3b, 0xc6, 0x4c, 0x03, 0x15, 0x8c, 0xf3, 0xe7, 0x1e,
  0xa8, 0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3
]⟩

theorem matchesDeployment :
    creation (adminWord (0x065259C4799A415065184B1e4d622517859A2adf : B256).toAdr)
      0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f = deploymentVector := by
  decide +kernel

theorem creation_size (w k : B256) : (creation w k).size = 128 := by
  simp only [creation, ByteArray.size_eq_length_toList, ByteArray.toList_eq_toList_data,
    List.length_append, List.length_cons, List.length_nil, B256.length_toBytes]
  rfl

theorem runtime_len : runtime.toList.length = 45 := by
  rw [← ByteArray.size_eq_length_toList]
  rfl

theorem window (w k : B256) : (creation w k).sliceD 83 45 0 = runtime.toList := by
  rw [ByteArray.sliceD_eq, ByteArray.toList_eq_toList_data]
  unfold creation
  dsimp only
  rw [List.sliceD, List.drop_length_append' (by simp [B256.length_toBytes]),
    List.takeD_eq_take _ (by rw [runtime_len]), ← runtime_len, List.take_length]

variable {s : Sevm} {b : Devm} {pc g : Nat} {w k : B256} {r : Execution}

/-- A PUSH32 reads the whole supplied word, regardless of its leading zeroes. -/
private theorem full {v : B256} (atPc : Ninst.At s.code pc (.push v.toBytes (by simp [B256.length_toBytes])))
    (tail : Runs (pc + 33) s (St b [v] .empty g) r) :
    Runs pc s (St b [] .empty (g + 3)) r := by
  exact advance atPc (by simp)
    (Ninst.runCompiled_pushB256Full (G := g) rfl (by exact Nat.zero_lt_succ _)) tail

private theorem store {i v : B256} (atPc : Ninst.At s.code pc (.reg .sstore))
    (hf : CoveredFork s.benvStat.fork) (hd : s.isStatic = false)
    (hs : gCallStipend < g + sstoreCost s b i v)
    (tail : Runs (pc + 1) s (St (afterSstore s b i v) [] .empty g) r) :
    Runs pc s (St b [i, v] .empty (g + sstoreCost s b i v)) r := by
  refine advance atPc (by simp) (Ninst.runCompiled_sstore_selected_setMach hf hs hd) ?_
  rw [← afterSstore_stateGas (sevm := s) (devm := b) (key := i) (value := v)]
  exact tail

private theorem copyRuntime (image : s.code = creation w k)
    (tail : Runs 80 s (St b [45] (Mem.empty.write 0 runtime.toList) g) r) :
    Runs 79 s (St b [0, 83, 45, 45] .empty (g + 15)) r := by
  have site : Ninst.At s.code 79 (.reg .codecopy) := by
    apply Ninst.at_of_slice
    rw [image, ByteArray.toList_eq_toList_data]
    exact ⟨1, rfl⟩
  have bytes : s.code.sliceD 83 45 0 = runtime.toList := image ▸ window w k
  refine advance site (by simp)
    (Ninst.runCompiled_codecopy_of (di := 0) (si := 83) (sz := 45) (s := [45])
      (G := g) (c := 15) (M := Mem.empty.write 0 runtime.toList) rfl ?_ ?_ rfl) tail
  · rw [St.extCost_eq rfl]; decide
  exact congrArg (Mem.empty.write 0) bytes

/-- Gas spent by the constructor before the 9, 000 gas code deposit. The two storage
costs include warm/cold charges, with the second computed after the first write. -/
def creationGas (s : Sevm) (b : Devm) (w k : B256) : Nat :=
  42 + sstoreCost s b 0 w + sstoreCost s (afterSstore s b 0 w) 1 k

def created (s : Sevm) (b : Devm) (w k : B256) (gas : Nat) : Devm :=
  (St (afterSstore s (afterSstore s b 0 w) 1 k) [] (Mem.empty.write 0 runtime.toList) gas).withOutput runtime.toList

/-- Direct execution of both SSTOREs, CODECOPY and RETURN in Jaune. -/
theorem constructor_run (image : s.code = creation w k) (fork : CoveredFork s.benvStat.fork)
    (dynamic : s.isStatic = false) (reserve : 9000 ≤ g) :
    Runs 0 s (St b [] .empty (g + creationGas s b w k)) (.ok (created s b w k g)) := by
  let c0 := sstoreCost s b 0 w
  let c1 := sstoreCost s (afterSstore s b 0 w) 1 k
  have gas : g + creationGas s b w k = g + 3 + 15 + 3 + 3 + 3 + 3 + c1 + 3 + 3 + c0 + 3 + 3 := by
    change g + (42 + c0 + c1) = _
    omega
  rw [gas]
  apply full (v := w)
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨33, rfl⟩
  refine push (x := 0) (v := 0) ?_ rfl (by simp) ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨2, rfl⟩
  refine store ?_ fork dynamic ?_ ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨1, rfl⟩
  · change 2300 < _; omega
  apply full (v := k)
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨33, rfl⟩
  refine push (x := 1) (v := 1) ?_ rfl (by simp) ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨2, rfl⟩
  refine store ?_ fork dynamic ?_ ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨1, rfl⟩
  · change 2300 < _; omega
  refine push (x := 45) (v := 45) ?_ rfl (by simp) ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨2, rfl⟩
  refine dup (i := 0) (v := 45) ?_ rfl (by simp) ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨1, rfl⟩
  refine push (x := 83) (v := 83) ?_ rfl (by simp) ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨2, rfl⟩
  refine push (x := 0) (v := 0) ?_ rfl (by simp) ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨2, rfl⟩
  apply copyRuntime image
  refine push (x := 0) (v := 0) ?_ rfl (by simp) ?_
  · apply Ninst.at_of_slice; rw [image, ByteArray.toList_eq_toList_data]; exact ⟨2, rfl⟩
  apply finish (out := runtime.toList) (mem := .empty) (sz := 45) (by decide) runtime_len.symm true
  apply Linst.at_of_slice (xs := []); rw [image, ByteArray.toList_eq_toList_data]; exact ⟨1, rfl⟩

private theorem after_store (s : Sevm) (d : Devm) (slot val : B256) :
    (afterSstore s d slot val).error = d.error ∧
    (afterSstore s d slot val).getStor s.currentTarget =
      (d.getStor s.currentTarget).set slot val := by
  unfold afterSstore
  rw [setStorVal_getStor_self]
  split <;> exact ⟨rfl, rfl⟩

private theorem empty_storage (msg : Msg) :
    (initDevm (processCreateMessage.msg msg)).getStor msg.currentTarget = .empty := by
  change ((processCreateMessage.msg msg).benv.state.get msg.currentTarget).stor = _
  dsimp only [processCreateMessage.msg, Msg.withBenv, Benv.setStor, addCreatedAccount,
    Benv.incrNonce, Benv.clearStorageWritesIfEmpty]
  rw [State.incrNonce_get_stor]
  unfold State.setStor
  split <;> simp only [State.get_setPresent_self, State.get_set_self, ite_self]

/-- Gas needed at the creation frame, including the code deposit. -/
def deployGas (msg : Msg) (v : Adr) (key : B256) : Nat :=
  let m := processCreateMessage.msg msg
  9000 + creationGas (initSevm m) (initDevm m) (adminWord v) key

private theorem deposit (msg : Msg) (raw : Devm)
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (hexec : exec (initEvm (processCreateMessage.msg msg)) = .ok raw)
    (err : raw.error = none) (output : raw.output = runtime.toList) (enough : 9000 ≤ raw.gasLeft) :
    ∃ post, processCreateMessage msg = .ok post ∧ post.error = none ∧
      post.getCode msg.currentTarget = runtime ∧
      post.getStor msg.currentTarget = raw.getStor msg.currentTarget := by
  have z : (processCreateMessage.msg msg).value = 0 := zero
  let touched := raw.recordTouch msg.benv.stat.rules true msg.currentTarget
  have out : touched.output = runtime.toList := output
  have len : touched.output.length = 45 := by rw [out, runtime_len]
  have per : touched.output.head? ≠ some 0xEF := by
    rw [out, ByteArray.toList_eq_toList_data]
    decide
  have max : touched.output.length ≤ msg.benv.stat.rules.code.maxCodeSize := by
    have cap : msg.benv.stat.rules.code.maxCodeSize = 24576 :=
      fork.cases (motive:= fun f => (Fork.ruleSet f).code.maxCodeSize = 24576) rfl rfl rfl rfl
    rw [len, cap]; decide
  have charge := processCreateMessage.chargeCodeGas_legacy_eq_ok (rules := msg.benv.stat.rules)
    (d := touched) fork.rules_stateGas_none per (by rw [len]; exact enough) max
  have deploy : processCreateMessage msg = .ok (liftCreatePost msg.currentTarget touched) :=
    processCreateMessage_ok_touch_of_exec_and_charge msg (Msg.benvAfterTransfer_of_value_zero z)
      create hexec err charge
  have facts := liftCreatePost_facts msg.currentTarget touched
  have acct := facts.2.2.1
  rw [out, ByteArray.toList_eq_toList_data] at acct
  refine ⟨_, deploy, facts.1.trans err, ?_, ?_⟩
  · unfold Devm.getCode Devm.getAcct
    rw [acct, Acct.clearIfEmpty_code]
  · have ne : ¬ ({ touched.state.get msg.currentTarget with code := runtime } : Acct).Empty :=
      fun h => (by decide : runtime.size ≠ 0) h.1
    unfold Devm.getStor Devm.getAcct
    rw [acct, Acct.clearIfEmpty_stor, ite_eq_right ne]
    rfl

private theorem final_facts (d : Devm) (g : Nat) (a : Adr) :
    let x := (St d [] (Mem.empty.write 0 runtime.toList) g).withOutput runtime.toList
    x.error = d.error ∧ x.output = runtime.toList ∧ x.gasLeft = g ∧
      x.getStor a = d.getStor a := ⟨rfl, rfl, rfl, rfl⟩

private theorem run_init (s : Sevm) (b : Devm) (w k : B256)
    (image : s.code = creation w k) (fork : CoveredFork s.benvStat.fork)
    (dynamic : s.isStatic = false) (gas : 9000 + creationGas s b w k ≤ b.gasLeft)
    (stack : b.stack = []) (mem : b.memory = .empty) (err : b.error = none)
    (empty : b.getStor s.currentTarget = .empty) :
    ∃ raw, Runs 0 s b (.ok raw) ∧ raw.error = none ∧ raw.output = runtime.toList ∧
      9000 ≤ raw.gasLeft ∧ raw.getStor s.currentTarget = (Stor.empty.set 0 w).set 1 k := by
  let cost := creationGas s b w k
  let g := b.gasLeft - cost
  have enough : 9000 ≤ g := Nat.le_sub_of_add_le gas
  have hpre : b = St b [] .empty (g + cost) := by
    unfold g
    rw [Nat.sub_add_cancel ((Nat.le_add_left _ _).trans gas)]
    exact St.self stack mem
  have run := constructor_run (s := s) (b := b) (w := w) (k := k) image fork dynamic enough
  have body : Runs 0 s b (.ok (created s b w k g)) :=
    Eq.mpr (congrArg (fun x => Runs 0 s x (.ok (created s b w k g))) hpre) run
  have a0 := after_store s b 0 w
  have a1 := after_store s (afterSstore s b 0 w) 1 k
  have f := final_facts (afterSstore s (afterSstore s b 0 w) 1 k) g s.currentTarget
  refine ⟨created s b w k g, body, ?_⟩
  unfold created
  rw [f.1, f.2.1, f.2.2.1, f.2.2.2, a1.1, a0.1, err, a1.2, a0.2, empty]
  exact ⟨rfl, rfl, enough, rfl⟩

/-- Starting at a zero-value, nonstatic creation message, Jaune settles the actual
constructor, stores the verifier with its zero counter in slot 0 and the full key in
slot 1, and installs the proxy. This includes the post-RETURN code-deposit charge. -/
theorem install (msg : Msg) (v : Adr) (key : B256)
    (image : msg.code = creation (adminWord v) key) (create : msg.codeAddress = none)
    (fork : CoveredFork msg.benv.stat.fork) (zero : msg.value = 0)
    (dynamic : msg.isStatic = false) (gas : deployGas msg v key ≤ msg.gas) :
    ∃ post, processCreateMessage msg = .ok post ∧ post.error = none ∧
      post.getCode msg.currentTarget = runtime ∧
      post.getStor msg.currentTarget = (Stor.empty.set 0 (adminWord v)).set 1 key := by
  let m := processCreateMessage.msg msg
  let s := initSevm m
  let b := initDevm m
  obtain ⟨raw, run, err, out, budget, stor⟩ :=
    run_init s b (adminWord v) key image fork dynamic gas rfl rfl rfl (empty_storage msg)
  have ex : exec (initEvm m) = .ok raw := (exec_iff_exec_eq _ _ _ _).mp run
  obtain ⟨post, d, clean, code, storage⟩ := deposit msg raw create fork zero ex err out budget
  exact ⟨post, d, clean, code, storage.trans stor⟩

end OwnerEvm.Proxy
