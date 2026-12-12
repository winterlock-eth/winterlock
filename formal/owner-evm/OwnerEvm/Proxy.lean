import OwnerEvm.ProxyRuntime
import OwnerEvm.FwdCall
import OwnerEvm.Main

/-! The EIP-1167 call at pc 31. The forwarding theorem assumes a run of the
implementation from precisely the frame the proxy opens. -/
namespace OwnerEvm.Proxy

open Jaune Blanc Blanc.Lift

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {s : Sevm} {b : Devm} {g : Nat}

def access (b : Devm) := accessCost implementation.toAdr b.accessedAddresses

def stipend (b : Devm) (g : Nat) := except64th (g - access b)

/-- The suspended proxy after warming the code address and paying for DELEGATECALL. -/
def parent (s : Sevm) (b : Devm) (g : Nat) :=
  callSpawnParent (addAccessedAddress (St b [0] (inputMem s) g) implementation.toAdr)
    (stipend b g + access b) 0 s.data.length 0 0

/-- Child entry, with all calldata and exactly the OwnerEvm.refines code image. -/
def child (s : Sevm) (b : Devm) (g : Nat) :=
  callMsg s (parent s b g) (stipend b g) s.value s.caller s.currentTarget
    implementation.toAdr false false s.data AdminOwner.code false

theorem child_context (s : Sevm) (b : Devm) (g : Nat) :
    let c := child s b g
    c.codeAddress = some implementation.toAdr ∧ c.code = AdminOwner.code ∧
    c.data = s.data ∧ c.caller = s.caller ∧ c.value = s.value ∧ c.currentTarget = s.currentTarget ∧
    c.isStatic = s.isStatic ∧ c.shouldTransferValue = false ∧
    (initDevm c).state = b.state ∧ (initDevm c).transientStorage = b.transientStorage :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem extended (s : Sevm) :
    memExtsSize (inputMem s).size [(0, s.data.length),(0, 0)] = (inputMem s).size := by
  apply memExtsSize_two (writtenAligned (by decide : Mem.empty.size % 32 = 0) s.data)
  · by_cases h : s.data = []
    · rw [h]; exact Nat.zero_le _
    · exact Mem.write_end_le_size _ 0 h
  · exact Nat.zero_le _

theorem parent_mem (s : Sevm) (b : Devm) (g : Nat) :
    (parent s b g).memory = inputMem s := by
  change Mem.extends (inputMem s) [(0, s.data.length),(0, 0)] = _
  rw [Mem.extends, extended]

private theorem plain : getDelegatedCodeAddress AdminOwner.code = none := by
  have n : ¬ isValidDelegation AdminOwner.code := fun h =>
    (by decide +kernel : AdminOwner.code.size ≠ eoaDelegatedCodeLength) h.1
  unfold getDelegatedCodeAddress
  rw [ite_eq_right n]

/-- At pc 31 the real bytecode creates this frame with this continuation. -/
theorem spawn (image : s.code = runtime)
    (target : b.state.getCode implementation.toAdr = AdminOwner.code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256) (paid : access b ≤ g) :
    Evm.step ⟨31, s, callPre s b g⟩ =
      .spawn (Frame.ofCall (child s b g)) (.call (parent s b g) 0 0) 32 := by
  let d := callPre s b g
  let d0 := addAccessedAddress (St b [0] (inputMem s) g) implementation.toAdr
  let n := s.data.length.toB256
  have size : n.toNat = s.data.length := wordSize bound
  have limit : stipend b g ≤ g - access b := Nat.sub_le _ _
  have split : calculateMsgCallGas 0 g.toB256.toNat g 0 (access b) =
      ⟨stipend b g + access b, stipend b g⟩ := by
    unfold calculateMsgCallGas
    rw [wordSize gasWord, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.sub_zero,
      Nat.min_eq_right (by change stipend b g ≤ g; omega)]
    rfl
  have ext : (St b [0] (inputMem s) g).extCost [(0, n.toNat),(0, 0)] = 0 := by
    unfold Devm.extCost
    rw [St.memory, size, extended, Nat.sub_self]
  have resolved : accessDelegation d0 implementation.toAdr =
      ⟨false, implementation.toAdr, AdminOwner.code, 0, d0⟩ := by
    have code : d0.state.getCode implementation.toAdr = AdminOwner.code := target
    rw [accessDelegation_plain (by rw [code]; exact plain), code]
  have step := Xinst.step_delegatecall_spawn (sevm := s) (devm := d)
    (gw := g.toB256) (cw := implementation) (iiw := 0) (isw := n) (oiw := 0) (osw := 0) (s := [0])
    (fork.callEra false) rfl ext resolved (by rfl : access b + 0 = access b)
    split (by change stipend b g + access b + 0 ≤ g; omega) depth
  have data : ((parent s b g).memory.read 0 s.data.length).1 = s.data :=
    readWrite .empty s.data
  have msg : delegatecallSpawnMsg s (parent s b g) (stipend b g)
      implementation.toAdr 0 s.data.length AdminOwner.code false = child s b g := by
    exact congrArg (fun x => callMsg s (parent s b g) (stipend b g) s.value s.caller
      s.currentTarget implementation.toAdr false false x AdminOwner.code false) data
  rw [size] at step
  have site : Ninst.At s.code 31 (.exec .delegatecall) := by rw [image]; rfl
  rw [Evm.step_next site, ← msg]
  exact congrArg (XStep.toStep 32) step

/-- The selected forks settle a clean child or roll back a revert before resuming.
The proxy requests a zero-length direct output window and keeps the full return buffer. -/
private theorem resume (p raw : Devm) (c : Msg) (ok : Bool)
    (fork : CoveredFork c.benv.stat.fork)
    (stack : p.stack = [0]) (clean : ok = true → raw.error = none) :
    ∃ d, Resume.run (.call p 0 0) ((Frame.ofCall c).settle (result ok raw)) =
          .ok (St d [flag ok, 0] p.memory (p.gasLeft + raw.gasLeft)) ∧
      d.returnData = raw.output ∧ d.state = (if ok then raw.state else c.benv.state) ∧
      d.error = p.error := by
  have room : p.stack.length < 1024 := by rw [stack]; decide
  have rules := fork.rules_stateGas_none
  have sweep : c.benv.stat.rules.settle.touchedSweep = false :=
    fork.shanghaiOnwards.rules_touchedSweep
  cases ok
  · let rolled := ((raw.withError (some .revert)).rollback c.benv.state c.tenv.transientStorage).withStorageWrites
      c.benv.storageWrites
    have settlement : (Frame.ofCall c).settle (result false raw) = .ok rolled := by
      simp only [result, Bool.false_eq_true, ite_false, Frame.settle, Frame.ofCall, Frame.settleMsg,
        executeCode.handleErrorWith, rules, executeCode.handleError, processMessage.settle, bind, Except.bind]
      change Except.ok (rolled.recordTouch c.benv.stat.rules _ c.currentTarget) = _
      rw [Devm.recordTouch_of_not_touchedSweep sweep]
    refine ⟨incorporateChildOnError p rolled rolled.output, ?_, rfl, rfl, rfl⟩
    rw [settlement, Resume.run_call_err (by rfl) room, stack]
    rfl
  · have settlement : (Frame.ofCall c).settle (result true raw) = .ok raw := by
      simp only [result, ite_true, Frame.settle, Frame.ofCall, Frame.settleMsg,
        executeCode.handleErrorWith, rules, executeCode.handleError, processMessage.settle,
        clean rfl, Option.isSome_none, Bool.false_eq_true, ite_false, bind, Except.bind,
        Devm.recordTouch_of_not_touchedSweep sweep]
    refine ⟨incorporateChildOnSuccess p raw raw.output, ?_, rfl, rfl, rfl⟩
    rw [settlement, Resume.run_call_ok (by rw [clean rfl]; rfl) room, stack]
    rfl

private theorem not_precompile (fork : CoveredFork s.benvStat.fork) :
    s.benvStat.rules.isPrecomp implementation.toAdr = false := by
  apply propext
  have n : ¬ s.benvStat.rules.isPrecomp implementation.toAdr := by
    apply fork.cases (motive:= fun f => ¬ (Fork.ruleSet f).isPrecomp implementation.toAdr)
    all_goals decide +kernel
  exact iff_of_false n Bool.false_ne_true

/-- An actual run of the delegated code from the computed child frame gives a run
of the proxy from entry. A normal return preserves the child's state. A revert
restores the original state. Both branches relay the complete output. -/
theorem forward {ok : Bool} {raw : Devm}
    (image : s.code = runtime) (target : b.state.getCode implementation.toAdr = AdminOwner.code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (run : Runs 0 (initSevm (child s b g)) (initDevm (child s b g)) (result ok raw))
    (clean : ok = true → raw.error = none)
    (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output ok ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (result ok post) ∧ post.output = raw.output ∧
      post.state = (if ok then raw.state else b.state) ∧ post.error = none := by
  let c := child s b g
  let p := parent s b g
  have enter : (Frame.ofCall c).enter = .run (initEvm c) :=
    Frame.enter_run_of_nonprecompile (f := Frame.ofCall c) (adr := implementation.toAdr)
      (benv := c.benv) rfl rfl (not_precompile fork)
  obtain ⟨d, resumeOk, ret, state, err⟩ := resume p raw c ok fork rfl clean
  let left := p.gasLeft + raw.gasLeft - afterCost (inputMem s) raw.output ok
  let post := (St d [] ((inputMem s).write 0 raw.output) left).withOutput raw.output
  refine ⟨post, ?_, rfl, state, err.trans fresh.2.2.2⟩
  have tail : Runs 32 s (St d [flag ok, 0] p.memory (p.gasLeft + raw.gasLeft)) (result ok post) := by
    have suffix := afterCall (s := s) (b := d) (m := inputMem s) (g := left) (ok := ok) image
      (writtenAligned (by decide : Mem.empty.size % 32 = 0) s.data) (by rw [ret]; exact size)
    have eq : left + afterCost (inputMem s) raw.output ok = p.gasLeft + raw.gasLeft :=
      Nat.sub_add_cancel budget
    rw [ret, eq] at suffix
    rw [parent_mem]
    exact suffix
  have mid : Runs 31 s (callPre s b g) (result ok post) :=
    ⟨.runOk (spawn image target fork depth bound gasWord paid) enter run.some resumeOk tail.some⟩
  have start := before image fresh.2.2.1 bound mid
  have entry := St.self fresh.1 fresh.2.1
  rw [gas] at entry
  exact Eq.mpr (congrArg (fun x => Runs 0 s x (result ok post)) entry) start

/-- The clean branch carries the existing owner's single-call refinement all the way
back to the proxy's storage and output. Sound is required at the actual child frame. -/
theorem refines {raw : Devm} {w : Owner.World} {e : Owner.Env}
    (image : s.code = runtime) (target : b.state.getCode implementation.toAdr = AdminOwner.code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (run : Runs 0 (initSevm (child s b g)) (initDevm (child s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (sound : Sound w e (initSevm (child s b g)) (initDevm (child s b g))) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.error = none ∧
      ((∃ c, Owner.step w e (stateOf (sto b s.currentTarget)) c = some (stateOf (sto post s.currentTarget))) ∨
       ((∀ a, Devm.getStor post a = Devm.getStor b a) ∧ post.output = toU8 (be 32 (selector s * 2 ^ 224)) ∧
         ∃ q, Owner.counts w e (stateOf (sto b s.currentTarget)) q = true ∧ About e.chain q (asked s))) := by
  obtain ⟨post, exec, output, state, err⟩ := forward (ok := true) (raw := raw)
    image target fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  have step := OwnerEvm.refines (sevm := initSevm (child s b g)) (pre := initDevm (child s b g))
    rfl ⟨rfl, rfl⟩ fork sound run.some
  have same : post.state = raw.state := state
  refine ⟨post, exec, err, ?_⟩
  rcases step with ⟨c, h⟩ | ⟨storage, ret, q⟩
  · have eq : sto post s.currentTarget = sto raw s.currentTarget := by
      unfold sto Devm.getStorVal Devm.getAcct
      rw [same]
    rw [eq]
    exact .inl ⟨c, h⟩
  · refine .inr ⟨fun a => ?_, output.trans ret, q⟩
    unfold Devm.getStor Devm.getAcct
    rw [same]
    exact storage a

end OwnerEvm.Proxy
