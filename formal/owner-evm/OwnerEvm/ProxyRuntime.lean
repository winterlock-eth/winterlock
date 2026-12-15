import OwnerEvm.ProxyBase

/-! The two straight-line parts of the signer's 45-byte runtime, before and after the
delegate call at pc 31. Offsets and operands are checked against the actual code. -/
namespace OwnerEvm.Proxy
open Jaune Blanc Blanc.Lift

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def implementation : B256 := 0xE84aFA7209adE375D34b3BC64c03158Cf3e71eA8

def runtime : ByteArray :=
  ⟨([0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73] ++
    implementation.toAdr.toBytes ++
    [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]).toArray⟩

variable {s : Sevm} {b : Devm} {pc g : Nat} {r : Execution} {st : List B256} {m : Mem}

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
theorem before (image : s.code = runtime) (empty : b.returnData = [])
    (bound : s.data.length < 2 ^ 256)
    (tail : Runs 31 s (callPre s b g) r) : Runs 0 s (St b [] .empty (g + beforeCost s)) r := by
  have z : b.returnData.length.toB256 = 0 := by rw [empty]; rfl
  have size := wordSize bound
  have gas : g + beforeCost s = g + 2 + 3 + 2 + 2 + 2 + 2 + 2 + copyCost .empty s.data.length + 2 + 2 + 2 := by
    unfold beforeCost; omega
  rw [gas]
  refine dataSize (by rw [image]; rfl) (by simp) ?_
  refine retSize (by rw [image]; rfl) z (by simp) ?_
  refine retSize (by rw [image]; rfl) z (by simp) ?_
  refine advance (op := .reg .calldatacopy) (by rw [image]; rfl) (by simp)
    (Ninst.runCompiled_calldatacopy_of (di := 0) (si := 0) (sz := s.data.length.toB256)
      (s := []) (M := inputMem s) (c := copyCost .empty s.data.length)
      (G := g + 2 + 3 + 2 + 2 + 2 + 2 + 2) rfl ?_ ?_ rfl) ?_
  · rw [size, St.extCost_eq rfl]; rfl
  · rw [size]; exact congrArg (Mem.empty.write 0) (Bytes.sliceD_zero_length rfl)
  change Runs 4 s (St b [] (inputMem s) (g + 2 + 3 + 2 + 2 + 2 + 2 + 2)) r
  refine retSize (by rw [image]; rfl) z (by simp) ?_
  refine retSize (by rw [image]; rfl) z (by simp) ?_
  refine retSize (by rw [image]; rfl) z (by simp) ?_
  refine dataSize (by rw [image]; rfl) (by simp) ?_
  refine retSize (by rw [image]; rfl) z (by simp) ?_
  refine advance (op := .push implementation.toAdr.toBytes (by decide)) (by rw [image]; rfl)
    (by simp) (Ninst.runCompiled_pushBytes (c := 3) (G := g + 2) rfl rfl (by simp [St.stack])
      (fun h => absurd h (by decide))) ?_
  change Runs 30 s (St b [implementation, 0, s.data.length.toB256, 0, 0, 0] (inputMem s) (g + 2)) r
  exact advance (op := .reg .gas) (by rw [image]; rfl) (by simp)
    (Ninst.runCompiled_gas (G := g) rfl (by simp [St.stack])) tail

def flag (ok : Bool) : B256 := if ok then 1 else 0

def branchCost (ok : Bool) : Nat := if ok then 1 else 0

private theorem branch {ok : Bool} {n : B256} (image : s.code = runtime)
    (tail : Runs (if ok then 44 else 42) s (St b [0, n] m g) r) :
    Runs 41 s (St b [43, flag ok, 0, n] m (g + branchCost ok + 10)) r := by
  have site : Jinst.At s.code 41 .jumpi := by rw [image]; rfl
  cases ok
  · have step := Evm.jumpi_cont_zero (devm := St b [43, 0, 0, n] m (g + 10)) (x := 43) (s := [0, n]) site
      rfl (by rw [St.gasLeft]; change 10 ≤ g + 10; omega)
    rw [St.gasLeft, show g + 10-gHigh = g from Nat.add_sub_cancel g 10] at step
    exact ⟨.cont step tail.some⟩
  · have step := Evm.jumpi_cont_jump (devm := St b [43, 1, 0, n] m (g + 1 + 10)) (x := 43) (w := 1)
      (s := [0, n]) site rfl (by decide) (by rw [St.gasLeft]; change 10 ≤ g + 1 + 10; omega)
      (by rw [image]; rfl)
    rw [St.gasLeft, show g + 1 + 10-gHigh = g + 1 from Nat.add_sub_cancel (g + 1) 10] at step
    have dest := Evm.jumpdest_cont (devm := St b [0, n] m (g + 1)) (sevm := s) (pc := 43)
      (by rw [image]; rfl) (Devm.burnBy_setMach_gas (G := g) rfl)
    exact ⟨.cont step (.cont dest tail.some)⟩

def afterCost (m : Mem) (out : Bytes) (ok : Bool) :=
  29 + copyCost m out.length + branchCost ok

def result (ok : Bool) (post : Devm) : Execution :=
  if ok then .ok post else .error (.revert, post)

/-- Bubble all bytes, on either branch. No ABI or length assumption beyond a single
EVM word is made about the child return data. -/
theorem afterCall {ok : Bool} (image : s.code = runtime) (aligned : m.size % 32 = 0)
    (bound : b.returnData.length < 2 ^ 256) :
    Runs 32 s (St b [flag ok, 0] m (g + afterCost m b.returnData ok))
      (result ok ((St b [] (m.write 0 b.returnData) g).withOutput b.returnData)) := by
  let n := b.returnData.length.toB256
  let rest := g + branchCost ok + 10 + 3 + 3 + 2 + 3
  have gas : g + afterCost m b.returnData ok = rest + copyCost m b.returnData.length + 3 + 3 + 2 := by
    unfold afterCost rest; omega
  have size : n.toNat = b.returnData.length := wordSize bound
  rw [gas]
  refine retSize (v := n) (by rw [image]; rfl) rfl (by simp) ?_
  refine dup (i := 2) (v := 0) (by rw [image]; rfl) rfl (by simp) ?_
  refine dup (i := 0) (v := 0) (by rw [image]; rfl) rfl (by simp) ?_
  refine advance (op := .reg .returndatacopy) (by rw [image]; rfl) (by simp)
    (Ninst.runCompiled_returndatacopy_of (di := 0) (ri := 0) (sz := n) (s := [flag ok, 0])
      (M := m.write 0 b.returnData) (c := copyCost m b.returnData.length) (G := rest) rfl ?_ ?_ ?_ rfl) ?_
  · rw [size, St.extCost_eq rfl]; rfl
  · rw [size]; exact Nat.zero_add _ |>.le
  · rw [size]; exact congrArg (m.write 0) (Bytes.sliceD_zero_length rfl)
  change Runs 36 s (St b [flag ok, 0] (m.write 0 b.returnData) rest) _
  refine swap (i := 0) (st':=[0, flag ok]) (by rw [image]; rfl) rfl ?_
  refine retSize (v := n) (by rw [image]; rfl) rfl (by simp) ?_
  refine swap (i := 1) (st':=[flag ok, 0, n]) (by rw [image]; rfl) rfl ?_
  refine push (x := 43) (v := 43) (by rw [image]; rfl) rfl (by simp) ?_
  apply branch image
  apply finish aligned size ok
  cases ok <;> rw [image] <;> rfl

end OwnerEvm.Proxy
