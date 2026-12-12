import Blanc.ForwardCall
import Blanc.Reverts
import Blanc.Lift.Deploy
import Blanc.CommonProofs.MemImage

/-! The signer's exact deployment bytes and steps over Jaune's execution relation.
The implementation address is the CREATE2 address in check-proofs.py. -/

namespace OwnerEvm.Proxy

open Jaune Blanc Blanc.Lift

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def implementation : B256 := 0xE84aFA7209adE375D34b3BC64c03158Cf3e71eA8

def runtime : ByteArray :=
  ⟨([0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73] ++
    implementation.toAdr.toBytes ++
    [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]).toArray⟩

/-- Two full-width pushes, including any leading zeroes, then copy and return. -/
def creation (w k : B256) : ByteArray :=
  ⟨⟨[0x7f] ++ w.toBytes ++ [0x60, 0, 0x55, 0x7f] ++ k.toBytes ++
    [0x60, 1, 0x55, 0x60, 0x2d, 0x80, 0x60, 0x53, 0x60, 0, 0x39, 0x60, 0, 0xf3] ++ runtime.toList⟩⟩

abbrev Runs (pc : Nat) (s : Sevm) (d : Devm) (r : Execution) := Nonempty (Exec pc s d r)

variable {s : Sevm} {b d d' : Devm} {pc g : Nat} {r : Execution} {st : List B256} {m : Mem}

/-- Specialize the pc-independent Blanc step to the actual pc. The only instruction
spawning a subframe, DELEGATECALL, will be handled directly by Exec.runOk. -/
theorem advance {op : Ninst} (atPc : Ninst.At s.code pc op)
    (plain : ∀ x, op ≠ .exec x)
    (h : Ninst.RunCompiled s d op d') (tail : Runs (pc + op.size) s d' r) :
    Runs pc s d r := by
  obtain ⟨xl, -, run⟩ := h
  have step := run pc
  unfold Ninst.StepRun at step
  refine ⟨.cont ?_ tail.some⟩
  rw [Evm.step_next atPc]
  cases op with
  | exec x => exact absurd rfl (plain x)
  | _ =>
    simp only [Ninst.step] at step ⊢
    try (split at step <;> simp_all only [↓reduceIte])
    all_goals (obtain ⟨-, he⟩ := Step.run_ofExecution.mp step; rw [← he]; rfl)

theorem push {x : UInt8} {v : B256}
    (atPc : Ninst.At s.code pc (.push [x] (by simp)))
    (val : Bytes.toB256 [x] = v) (room : st.length < 1024)
    (tail : Runs (pc + 2) s (St b (v :: st) m g) r) :
    Runs pc s (St b st m (g + 3)) r := by
  subst v
  exact advance atPc (by simp)
    (Ninst.runCompiled_pushBytes (G := g) (c := 3) rfl rfl room (by simp)) tail

theorem dup {i : Fin 16} {v : B256} (atPc : Ninst.At s.code pc (.reg (.dup i)))
    (get : st[i.val]? = some v) (room : st.length < 1024)
    (tail : Runs (pc + 1) s (St b (v :: st) m g) r) :
    Runs pc s (St b st m (g + 3)) r := by
  exact advance atPc (by simp)
    (Ninst.runCompiled_dup (G := g) get rfl room) tail

theorem wordSize {n : Nat} (h : n < 2 ^ 256) : (Nat.toB256 n).toNat = n := by
  rw [B256.toNat_toB256, Nat.lo, Nat.mod_eq_of_lt h]

theorem readWrite (mem : Mem) (data : Bytes) :
    ((mem.write 0 data).read 0 data.length).1 = data := by
  cases data with
  | nil => rfl
  | cons _ _ => exact Mem.read_write_zero _ (by simp)

theorem writtenAligned {mem : Mem} (am : mem.size % 32 = 0) (out : Bytes) :
    (mem.write 0 out).size % 32 = 0 := by
  rw [Mem.size_write_of_size rfl am rfl]
  exact memExtSize_mod_32 am

/-- RETURN or REVERT reads back the complete preceding copy, including the zero-length case. -/
theorem finish {mem : Mem} {out : Bytes} {sz : B256} (am : mem.size % 32 = 0)
    (len : sz.toNat = out.length) (ok : Bool)
    (site : Linst.At s.code pc (if ok then .return_ else .revert)) :
    let m' := mem.write 0 out
    let final := (St b [] m' g).withOutput out
    Runs pc s (St b [0, sz] m' g) (if ok then .ok final else .error (.revert, final)) := by
  let m' := mem.write 0 out
  have fits : memExtSize m'.size (0 : B256).toNat sz.toNat = m'.size := by
    rw [len]
    apply memExtSize_of_le (writtenAligned am out)
    by_cases h : out = []
    · rw [h]; exact Nat.zero_le _
    · exact Mem.write_end_le_size _ 0 h
  let pre := St b [0, sz] m' g
  have cost : pre.extCost [⟨(0 : B256).toNat, sz.toNat⟩] = 0 := by
    rw [St.extCost_eq rfl, fits, Nat.sub_self]
  have read : (pre.setMach ⟨[], pre.memory, pre.gasLeft -
      pre.extCost [⟨(0 : B256).toNat, sz.toNat⟩], pre.stateGas⟩).memRead 0 sz.toNat =
      ⟨out, St b [] m' g⟩ := by
    rw [cost, Nat.sub_zero]
    change ((m'.read 0 sz.toNat).1, (St b [] m' g).withMemory (m'.read 0 sz.toNat).2) = _
    have same : (m'.read 0 sz.toNat).2 = m' := Mem.read_snd_eq_self fits
    rw [same, len, readWrite]
    rfl
  refine ⟨.halt ?_⟩
  rw [Evm.step_last site]
  cases ok
  · exact congrArg Step.halt (Linst.run_revert_eq_error (devm := pre) (i := 0) (sz := sz)
      (s := []) (sevm := s) rfl (by rw [cost]; exact Nat.zero_le _) read)
  · exact congrArg Step.halt (Linst.run_return_eq_ok (devm := pre) (i := 0) (sz := sz)
      (s := []) (sevm := s) rfl (by rw [cost]; exact Nat.zero_le _) read)

end OwnerEvm.Proxy
