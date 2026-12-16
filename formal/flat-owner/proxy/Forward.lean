import OwnerEvm.ProxyBase
import OwnerEvm.FwdCall
import Blanc.CodeTrie
import Flat.Agile.Safety

/-! EIP-1167 forwarding for the flat owner. A member's code is the 45-byte
proxy followed by its 32-byte genesis key, which the implementation reads with
EXTCODECOPY. Each opcode is checked against the pinned member image for every
key. The run ends at RETURN (pc 44) or REVERT (pc 42) and never reaches the key.
The child implementation is an explicit parameter. -/

namespace FlatProxy
open Jaune Blanc Blanc.Lift
open OwnerEvm (accessDelegation_plain memExtsSize_two)
open OwnerEvm.Proxy (Runs advance push dup wordSize readWrite writtenAligned finish)

def implementation : B256 := 0x2b7c32Af06a1cE9946CaA08B5917F554C5f06435

def proxyBytes : List UInt8 :=
  [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73] ++
    implementation.toAdr.toBytes ++
    [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]

/-- The 45-byte ERC-1167 proxy every member's code begins with. -/
def proxy : ByteArray := ⟨proxyBytes.toArray⟩

/-- A member's runtime: the proxy followed by its genesis key, big-endian. -/
def runtime (key : B256) : ByteArray := ⟨(proxyBytes ++ key.toBytes).toArray⟩

/-- Pin the length so resolution cannot follow a delegation designator.
The deployment check additionally pins the compiled bytes by hash. -/
def implementationSize : Nat := 19629

abbrev Body := { code : ByteArray // code.size = implementationSize }

theorem proxy_len : proxy.size = 45 := by decide +kernel

theorem runtime_len (key : B256) : (runtime key).size = 77 := by
  simp only [runtime, ByteArray.size, List.size_toArray, List.length_append, B256.length_toBytes]
  decide

theorem runtime_bytes (key : B256) : (runtime key).data.toList = proxy.data.toList ++ key.toBytes := rfl

/-- Decoding at `j` reads the byte, the next byte for the three EIP-8024
instructions and the immediate of a PUSH, nothing else. -/
theorem getInst_eq_of {a b : ByteArray} {i j : Nat} (hi : i < a.size) (hj : j < b.size)
    (hab : a[i] = b[j])
    (h1 : b[j] = 0xE6 ∨ b[j] = 0xE7 ∨ b[j] = 0xE8 → a.byteD (i + 1) = b.byteD (j + 1))
    (hs : b[j].toInstType = .P →
      a.sliceD (i + 1) (b[j].toNat - 95) 0 = b.sliceD (j + 1) (b[j].toNat - 95) 0) :
    a.getInst i = b.getInst j := by
  unfold ByteArray.getInst
  simp only [hi, hj, ↓reduceDIte]
  split <;> rename_i h₁ <;> have h₂ := hab ▸ h₁
  · split <;> split <;> (try split) <;>
      simp_all +decide only [heq_eq_eq, reduceCtorEq, not_isEmpty_of_nonempty,
        IsEmpty.forall_iff, implies_true, imp_false, true_or, or_true]
  all_goals split <;> rename_i h₃ <;> (try (rw [h₂] at h₃; cases h₃))
  · simp only [hab]
  · simp only [hab]
  · simp only [hab]
  · simp only [hab, hs h₂]

/-- The first 45 bytes of a member's code are the proxy, whatever the key. -/
theorem byteD_prefix (key : B256) {n : Nat} (lt : n < 45) : (runtime key).byteD n = proxy.byteD n := by
  have h1 : n < (runtime key).size := by rw [runtime_len]; omega
  have h2 : n < proxy.size := by rw [proxy_len]; exact lt
  have h3 : n < proxyBytes.length := by rw [← List.size_toArray]; exact h2
  simp only [ByteArray.byteD, h1, h2, ↓reduceDIte, ByteArray.getElem_eq_getElem_data]
  simp only [runtime, proxy, List.getElem_toArray]
  exact List.getElem_append_left h3

theorem byte_prefix (key : B256) {n : Nat} (lt : n < 45) (h1 : n < (runtime key).size)
    (h2 : n < proxy.size) : (runtime key)[n] = proxy[n] := by
  have := byteD_prefix key lt
  simpa only [ByteArray.byteD, h1, h2, ↓reduceDIte] using this

/-- Every pc of the proxy decodes the same instruction with the key behind it:
no instruction in the first 45 bytes reads past them. -/
theorem decode_prefix (key : B256) (pc : Nat) (lt : pc < 45) :
    (runtime key).getInst pc = proxy.getInst pc := by
  have hi : pc < (runtime key).size := by rw [runtime_len]; omega
  have hj : pc < proxy.size := by rw [proxy_len]; exact lt
  have code : proxy[pc] = proxy.byteD pc := by simp only [ByteArray.byteD, hj, ↓reduceDIte]
  refine getInst_eq_of hi hj (byte_prefix key lt hi hj) ?_ ?_
  · intro e
    have none : ∀ n < 45, proxy.byteD n ≠ 0xE6 ∧ proxy.byteD n ≠ 0xE7 ∧ proxy.byteD n ≠ 0xE8 := by
      decide +kernel
    rw [code] at e
    have := none pc lt
    rcases e with e | e | e <;> simp_all
  · intro push
    have fits : ∀ n < 45, (proxy.byteD n).toInstType = .P →
        n + 1 + ((proxy.byteD n).toNat - 95) ≤ 45 := by
      decide +kernel
    rw [code] at push ⊢
    have f := fits pc lt push
    rw [sliceD_eq_map_byteD, sliceD_eq_map_byteD]
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    exact byteD_prefix key (by omega)

/-- The JUMPDEST scan below a proxy pc sees only proxy bytes. -/
theorem noPush_prefix (key : B256) (k m : Nat) (le : k ≤ 45) :
    noPushBefore (runtime key) k m = noPushBefore proxy k m := by
  induction k generalizing m with
  | zero => cases m <;> rfl
  | succ k ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have h1 : k < (runtime key).size := by rw [runtime_len]; omega
      have h2 : k < proxy.size := by rw [proxy_len]; omega
      simp only [noPushBefore, h1, h2, ↓reduceDIte, byte_prefix key (by omega) h1 h2,
        ih m (by omega), ih 32 (by omega)]

/-- The proxy's only jump destination, the JUMPDEST at 43, also with the key behind it. -/
theorem jump_prefix (key : B256) : jumpable (runtime key) 43 = true := by
  have h1 : 43 < (runtime key).size := by rw [runtime_len]; omega
  have h2 : 43 < proxy.size := by rw [proxy_len]; omega
  have proxyJump : jumpable proxy 43 = true := by decide +kernel
  unfold jumpable at proxyJump ⊢
  simp only [h1, h2, ↓reduceDIte, byte_prefix key (by omega) h1 h2,
    noPush_prefix key 43 32 (by omega)] at proxyJump ⊢
  exact proxyJump

/-- A site of the member's code at a proxy pc, read off the proxy alone. -/
theorem atProxy {code : ByteArray} {key : B256} {pc : Nat} {i : Inst} (image : code = runtime key)
    (lt : pc < 45) (at_ : proxy.getInst pc = some i) : code.getInst pc = some i := by
  rw [image, decode_prefix key pc lt, at_]

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {s : Sevm} {b : Devm} {pc g : Nat} {r : Execution} {st : List B256} {m : Mem} {key : B256}

private theorem dataSize (site : Ninst.At s.code pc (.reg .calldatasize))
    (room : st.length < 1024) (tail : Runs (pc + 1) s (St b (s.data.length.toB256 :: st) m g) r) :
    Runs pc s (St b st m (g + 2)) r :=
  advance site (by simp) (Ninst.runCompiled_pushItem (cost := gBase)
    (x := s.data.length.toB256) (G := g) (by simp) rfl rfl room) tail

private theorem retSize {v : B256} (site : Ninst.At s.code pc (.reg .returndatasize))
    (val : b.returnData.length.toB256 = v) (room : st.length < 1024)
    (tail : Runs (pc + 1) s (St b (v :: st) m g) r) :
    Runs pc s (St b st m (g + 2)) r := by
  subst v
  exact advance site (by simp) (Ninst.runCompiled_pushItem (cost := gBase)
    (x := b.returnData.length.toB256) (G := g) (by simp) rfl rfl room) tail

private theorem swap {i : Fin 16} {st' : List B256}
    (site : Ninst.At s.code pc (.reg (.swap i))) (ex : Jaune.List.swap st i.val = some st')
    (tail : Runs (pc + 1) s (St b st' m g) r) : Runs pc s (St b st m (g + 3)) r :=
  advance site (by simp) (Ninst.runCompiled_swap (G := g) ex rfl) tail

/-- Both CALLDATACOPY and RETURNDATACOPY start at 0 and pay per 32-byte word plus expansion. -/
def copyCost (m : Mem) (n : Nat) : Nat :=
  3 + 3 * ceilDiv n 32 + (calculateMemoryGasCost (memExtSize m.size 0 n) - calculateMemoryGasCost m.size)

def beforeCost (s : Sevm) := 21 + copyCost .empty s.data.length

def inputMem (s : Sevm) := Mem.empty.write 0 s.data

def callPre (s : Sevm) (b : Devm) (g : Nat) :=
  St b [g.toB256, implementation, 0, s.data.length.toB256, 0, 0, 0] (inputMem s) g

/-- After copying the complete calldata, push zero output window, input length,
offset zero, the exact implementation and the remaining gas. -/
theorem before (image : s.code = runtime key) (empty : b.returnData = [])
    (bound : s.data.length < 2 ^ 256)
    (tail : Runs 31 s (callPre s b g) r) : Runs 0 s (St b [] .empty (g + beforeCost s)) r := by
  have z : b.returnData.length.toB256 = 0 := by rw [empty]; rfl
  have size := wordSize bound
  have gas : g + beforeCost s = g + 2 + 3 + 2 + 2 + 2 + 2 + 2 + copyCost .empty s.data.length + 2 + 2 + 2 := by
    unfold beforeCost; omega
  rw [gas]
  refine dataSize (atProxy image (by decide) (by rfl)) (by simp) ?_
  refine retSize (atProxy image (by decide) (by rfl)) z (by simp) ?_
  refine retSize (atProxy image (by decide) (by rfl)) z (by simp) ?_
  refine advance (op := .reg .calldatacopy) (atProxy image (by decide) (by rfl)) (by simp)
    (Ninst.runCompiled_calldatacopy_of (di := 0) (si := 0) (sz := s.data.length.toB256)
      (s := []) (M := inputMem s) (c := copyCost .empty s.data.length)
      (G := g + 2 + 3 + 2 + 2 + 2 + 2 + 2) rfl ?_ ?_ rfl) ?_
  · rw [size, St.extCost_eq rfl]; rfl
  · rw [size]; exact congrArg (Mem.empty.write 0) (Bytes.sliceD_zero_length rfl)
  change Runs 4 s (St b [] (inputMem s) (g + 2 + 3 + 2 + 2 + 2 + 2 + 2)) r
  refine retSize (atProxy image (by decide) (by rfl)) z (by simp) ?_
  refine retSize (atProxy image (by decide) (by rfl)) z (by simp) ?_
  refine retSize (atProxy image (by decide) (by rfl)) z (by simp) ?_
  refine dataSize (atProxy image (by decide) (by rfl)) (by simp) ?_
  refine retSize (atProxy image (by decide) (by rfl)) z (by simp) ?_
  refine advance (op := .push implementation.toAdr.toBytes (by decide)) (atProxy image (by decide) (by rfl))
    (by simp) (Ninst.runCompiled_pushBytes (c := 3) (G := g + 2) rfl rfl (by simp [St.stack])
      (fun h => absurd h (by decide))) ?_
  change Runs 30 s (St b [implementation, 0, s.data.length.toB256, 0, 0, 0] (inputMem s) (g + 2)) r
  exact advance (op := .reg .gas) (atProxy image (by decide) (by rfl)) (by simp)
    (Ninst.runCompiled_gas (G := g) rfl (by simp [St.stack])) tail

def flag (ok : Bool) : B256 := if ok then 1 else 0

def branchCost (ok : Bool) : Nat := if ok then 1 else 0

private theorem branch {ok : Bool} {n : B256} (image : s.code = runtime key)
    (tail : Runs (if ok then 44 else 42) s (St b [0, n] m g) r) :
    Runs 41 s (St b [43, flag ok, 0, n] m (g + branchCost ok + 10)) r := by
  have site : Jinst.At s.code 41 .jumpi := atProxy image (by decide) (by rfl)
  cases ok
  · have step := Evm.jumpi_cont_zero (devm := St b [43, 0, 0, n] m (g + 10)) (x := 43) (s := [0, n]) site
      rfl (by rw [St.gasLeft]; change 10 ≤ g + 10; omega)
    rw [St.gasLeft, show g + 10-gHigh = g from Nat.add_sub_cancel g 10] at step
    exact ⟨.cont step tail.some⟩
  · have step := Evm.jumpi_cont_jump (devm := St b [43, 1, 0, n] m (g + 1 + 10)) (x := 43) (w := 1)
      (s := [0, n]) site rfl (by decide) (by rw [St.gasLeft]; change 10 ≤ g + 1 + 10; omega)
      (by rw [image]; exact jump_prefix key)
    rw [St.gasLeft, show g + 1 + 10-gHigh = g + 1 from Nat.add_sub_cancel (g + 1) 10] at step
    have dest := Evm.jumpdest_cont (devm := St b [0, n] m (g + 1)) (sevm := s) (pc := 43)
      (atProxy image (by decide) (by rfl)) (Devm.burnBy_setMach_gas (G := g) rfl)
    exact ⟨.cont step (.cont dest tail.some)⟩

def afterCost (m : Mem) (out : Bytes) (ok : Bool) :=
  29 + copyCost m out.length + branchCost ok

def result (ok : Bool) (post : Devm) : Execution :=
  if ok then .ok post else .error (.revert, post)

/-- Bubble all bytes, on either branch. No ABI or length assumption beyond a single
EVM word is made about the child return data. -/
theorem afterCall {ok : Bool} (image : s.code = runtime key) (aligned : m.size % 32 = 0)
    (bound : b.returnData.length < 2 ^ 256) :
    Runs 32 s (St b [flag ok, 0] m (g + afterCost m b.returnData ok))
      (result ok ((St b [] (m.write 0 b.returnData) g).withOutput b.returnData)) := by
  let n := b.returnData.length.toB256
  let rest := g + branchCost ok + 10 + 3 + 3 + 2 + 3
  have gas : g + afterCost m b.returnData ok = rest + copyCost m b.returnData.length + 3 + 3 + 2 := by
    unfold afterCost rest; omega
  have size : n.toNat = b.returnData.length := wordSize bound
  rw [gas]
  refine retSize (v := n) (atProxy image (by decide) (by rfl)) rfl (by simp) ?_
  refine dup (i := 2) (v := 0) (atProxy image (by decide) (by rfl)) rfl (by simp) ?_
  refine dup (i := 0) (v := 0) (atProxy image (by decide) (by rfl)) rfl (by simp) ?_
  refine advance (op := .reg .returndatacopy) (atProxy image (by decide) (by rfl)) (by simp)
    (Ninst.runCompiled_returndatacopy_of (di := 0) (ri := 0) (sz := n) (s := [flag ok, 0])
      (M := m.write 0 b.returnData) (c := copyCost m b.returnData.length) (G := rest) rfl ?_ ?_ ?_ rfl) ?_
  · rw [size, St.extCost_eq rfl]; rfl
  · rw [size]; exact Nat.zero_add _ |>.le
  · rw [size]; exact congrArg (m.write 0) (Bytes.sliceD_zero_length rfl)
  change Runs 36 s (St b [flag ok, 0] (m.write 0 b.returnData) rest) _
  refine swap (i := 0) (st':=[0, flag ok]) (atProxy image (by decide) (by rfl)) rfl ?_
  refine retSize (v := n) (atProxy image (by decide) (by rfl)) rfl (by simp) ?_
  refine swap (i := 1) (st':=[flag ok, 0, n]) (atProxy image (by decide) (by rfl)) rfl ?_
  refine push (x := 43) (v := 43) (atProxy image (by decide) (by rfl)) rfl (by simp) ?_
  apply branch image
  apply finish aligned size ok
  cases ok <;> exact atProxy image (by decide) (by rfl)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {s : Sevm} {b : Devm} {g : Nat} {key : B256}

def access (b : Devm) := accessCost implementation.toAdr b.accessedAddresses

def stipend (b : Devm) (g : Nat) := except64th (g - access b)

/-- The GAS instruction pushes only the low 256 bits. StaticAnswered
abstracts over the grant, so inversion must also cover larger balances. -/
def grant (b : Devm) (g : Nat) := min g.toB256.toNat (stipend b g)

def parentAt (s : Sevm) (b : Devm) (g amount : Nat) :=
  callSpawnParent (addAccessedAddress (St b [0] (inputMem s) g) implementation.toAdr)
    (amount + access b) 0 s.data.length 0 0

def childAt (body : Body) (s : Sevm) (b : Devm) (g amount : Nat) :=
  callMsg s (parentAt s b g amount) amount s.value s.caller s.currentTarget
    implementation.toAdr false false s.data body.val false

/-- The suspended proxy after warming the code address and paying for DELEGATECALL. -/
def parent (s : Sevm) (b : Devm) (g : Nat) := parentAt s b g (stipend b g)

/-- Child entry, with all calldata and the pinned implementation. -/
def child (body : Body) (s : Sevm) (b : Devm) (g : Nat) := childAt body s b g (stipend b g)

theorem child_context (body : Body) (s : Sevm) (b : Devm) (g : Nat) :
    let c := child body s b g
    c.codeAddress = some implementation.toAdr ∧ c.code = body.val ∧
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

theorem parentAt_mem (s : Sevm) (b : Devm) (g amount : Nat) :
    (parentAt s b g amount).memory = inputMem s := by
  change Mem.extends (inputMem s) [(0, s.data.length),(0, 0)] = _
  rw [Mem.extends, extended]

theorem parent_mem (s : Sevm) (b : Devm) (g : Nat) :
    (parent s b g).memory = inputMem s := parentAt_mem ..

private theorem plain {body : Body} : getDelegatedCodeAddress body.val = none := by
  have n : ¬ isValidDelegation body.val := fun h =>
    (by rw [body.property]; decide : body.val.size ≠ eoaDelegatedCodeLength) h.1
  unfold getDelegatedCodeAddress
  rw [ite_eq_right n]

/-- At pc 31 the real bytecode creates this frame with this continuation. -/
theorem spawnAt {body : Body} (image : s.code = runtime key)
    (target : b.state.getCode implementation.toAdr = body.val)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (bound : s.data.length < 2 ^ 256) (paid : access b ≤ g) :
    Evm.step ⟨31, s, callPre s b g⟩ =
      .spawn (Frame.ofCall (childAt body s b g (grant b g))) (.call (parentAt s b g (grant b g)) 0 0) 32 := by
  let d := callPre s b g
  let d0 := addAccessedAddress (St b [0] (inputMem s) g) implementation.toAdr
  let n := s.data.length.toB256
  have size : n.toNat = s.data.length := wordSize bound
  have limit : grant b g ≤ g - access b := (Nat.min_le_right _ _).trans (show stipend b g ≤ _ from Nat.sub_le _ _)
  have split : calculateMsgCallGas 0 g.toB256.toNat g 0 (access b) =
      ⟨grant b g + access b, grant b g⟩ := by
    unfold calculateMsgCallGas
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.sub_zero]
    rfl
  have ext : (St b [0] (inputMem s) g).extCost [(0, n.toNat),(0, 0)] = 0 := by
    unfold Devm.extCost
    rw [St.memory, size, extended, Nat.sub_self]
  have resolved : accessDelegation d0 implementation.toAdr =
      ⟨false, implementation.toAdr, body.val, 0, d0⟩ := by
    have code : d0.state.getCode implementation.toAdr = body.val := target
    rw [accessDelegation_plain (by rw [code]; exact plain), code]
  have step := Xinst.step_delegatecall_spawn (sevm := s) (devm := d)
    (gw := g.toB256) (cw := implementation) (iiw := 0) (isw := n) (oiw := 0) (osw := 0) (s := [0])
    (fork.callEra false) rfl ext resolved (by rfl : access b + 0 = access b)
    split (by change grant b g + access b + 0 ≤ g; omega) depth
  have data : ((parentAt s b g (grant b g)).memory.read 0 s.data.length).1 = s.data :=
    readWrite .empty s.data
  have msg : delegatecallSpawnMsg s (parentAt s b g (grant b g)) (grant b g)
      implementation.toAdr 0 s.data.length body.val false = childAt body s b g (grant b g) := by
    exact congrArg (fun x => callMsg s (parentAt s b g (grant b g)) (grant b g) s.value s.caller
      s.currentTarget implementation.toAdr false false x body.val false) data
  rw [size] at step
  have site : Ninst.At s.code 31 (.exec .delegatecall) := atProxy image (by decide) (by rfl)
  rw [Evm.step_next site, ← msg]
  exact congrArg (XStep.toStep 32) step

theorem spawn {body : Body} (image : s.code = runtime key)
    (target : b.state.getCode implementation.toAdr = body.val)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256) (paid : access b ≤ g) :
    Evm.step ⟨31, s, callPre s b g⟩ =
      .spawn (Frame.ofCall (child body s b g)) (.call (parent s b g) 0 0) 32 := by
  have eq : grant b g = stipend b g := by
    have le : stipend b g ≤ g := (show stipend b g ≤ g - access b from Nat.sub_le _ _).trans (Nat.sub_le _ _)
    rw [grant,wordSize gasWord,Nat.min_eq_right le]
  have step := spawnAt image target fork depth bound paid
  rw [eq] at step
  exact step

/-- The selected forks settle a clean child or roll back a revert before resuming.
The proxy requests a zero-length direct output window and keeps the full return buffer. -/
private theorem resume (p raw : Devm) (c : Msg) (ok : Bool)
    (fork : CoveredFork c.benv.stat.fork)
    (stack : p.stack = [0]) (clean : ok = true → raw.error = none) :
    ∃ d, Resume.run (.call p 0 0) ((Frame.ofCall c).settle (result ok raw)) =
          .ok (St d [flag ok, 0] p.memory (p.gasLeft + raw.gasLeft)) ∧
      d.returnData = raw.output ∧ d.state = (if ok then raw.state else c.benv.state) ∧
      d.error = p.error ∧ d.logs = (if ok then p.logs ++ raw.logs else p.logs) := by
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
    refine ⟨incorporateChildOnError p rolled rolled.output, ?_, rfl, rfl, rfl, rfl⟩
    rw [settlement, Resume.run_call_err (by rfl) room, stack]
    rfl
  · have settlement : (Frame.ofCall c).settle (result true raw) = .ok raw := by
      simp only [result, ite_true, Frame.settle, Frame.ofCall, Frame.settleMsg,
        executeCode.handleErrorWith, rules, executeCode.handleError, processMessage.settle,
        clean rfl, Option.isSome_none, Bool.false_eq_true, ite_false, bind, Except.bind,
        Devm.recordTouch_of_not_touchedSweep sweep]
    refine ⟨incorporateChildOnSuccess p raw raw.output, ?_, rfl, rfl, rfl, rfl⟩
    rw [settlement, Resume.run_call_ok (by rw [clean rfl]; rfl) room, stack]
    rfl

theorem not_precompile (fork : CoveredFork s.benvStat.fork) :
    s.benvStat.rules.isPrecomp implementation.toAdr = false := by
  apply propext
  have n : ¬ s.benvStat.rules.isPrecomp implementation.toAdr := by
    apply fork.cases (motive:= fun f => ¬ (Fork.ruleSet f).isPrecomp implementation.toAdr)
    all_goals decide +kernel
  exact iff_of_false n Bool.false_ne_true

/-- An actual run of the delegated code from the computed child frame gives a run
of the proxy from entry. A normal return preserves the child's state and appends
its logs. A revert restores the original state and log prefix. Both branches
relay the complete output. -/
theorem forward {body : Body} {ok : Bool} {raw : Devm}
    (image : s.code = runtime key) (target : b.state.getCode implementation.toAdr = body.val)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (result ok raw))
    (clean : ok = true → raw.error = none)
    (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output ok ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (result ok post) ∧ post.output = raw.output ∧
      post.state = (if ok then raw.state else b.state) ∧ post.error = none ∧
      post.logs = (if ok then b.logs ++ raw.logs else b.logs) := by
  let c := child body s b g
  let p := parent s b g
  have enter : (Frame.ofCall c).enter = .run (initEvm c) :=
    Frame.enter_run_of_nonprecompile (f := Frame.ofCall c) (adr := implementation.toAdr)
      (benv := c.benv) rfl rfl (not_precompile fork)
  obtain ⟨d, resumeOk, ret, state, err, logs⟩ := resume p raw c ok fork rfl clean
  let left := p.gasLeft + raw.gasLeft - afterCost (inputMem s) raw.output ok
  let post := (St d [] ((inputMem s).write 0 raw.output) left).withOutput raw.output
  refine ⟨post, ?_, rfl, state, err.trans fresh.2.2.2, logs⟩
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

/-- If a clean child execution implements a step of the flat authority
model at the delegated address, the same step and its surviving manager
hold at the member. Rep can relate a world and address to multiple possible
histories. Proving the child step itself is a separate obligation. -/
theorem lifts_step {body : Body} {raw : Devm}
    (image : s.code = runtime key) (target : b.state.getCode implementation.toAdr = body.val)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (Rep : Jaune.State → Adr → Flat.Agile.State → Prop)
    (e : Flat.Agile.Env) (d : Flat.Agile.Domain) (a : Flat.Agile.Action)
    (pre : Flat.Agile.State) (r : Flat.Agile.Row)
    (live : Rep b.state s.currentTarget pre)
    (childStep : Rep (initDevm (child body s b g)).state (child body s b g).currentTarget pre →
      ∃ t, Flat.Agile.step e d pre a r = some t ∧ Rep raw.state (child body s b g).currentTarget t) :
    ∃ post t, Runs 0 s b (.ok post) ∧ post.error = none ∧ post.output = raw.output ∧
      Flat.Agile.step e d pre a r = some t ∧ Rep post.state s.currentTarget t ∧
      Flat.Agile.manager e t r = true := by
  obtain ⟨post, exec, output, state, err, _⟩ := forward (ok := true) (raw := raw)
    image target fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  obtain ⟨t, step, rep⟩ := childStep live
  refine ⟨post, t, exec, err, output, step, ?_, (Flat.Agile.applied step).2⟩
  rw [state]
  exact rep

end FlatProxy

#print axioms FlatProxy.proxy_len
#print axioms FlatProxy.runtime_len
#print axioms FlatProxy.runtime_bytes
#print axioms FlatProxy.decode_prefix
#print axioms FlatProxy.jump_prefix
#print axioms FlatProxy.before
#print axioms FlatProxy.afterCall
#print axioms FlatProxy.child_context
#print axioms FlatProxy.spawn
#print axioms FlatProxy.forward
#print axioms FlatProxy.lifts_step
#eval FlatProxy.implementationSize
#eval IO.println (toString (FlatProxy.proxy.toList.map UInt8.toNat))
open Jaune in
#eval IO.println (toString ((FlatProxy.runtime
  (Nat.toB256 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f)).toList.map UInt8.toNat))
