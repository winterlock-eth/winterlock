import FlatV.LivePresence
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f n id : Nat}

theorem loadedState (s : Sevm) (b : Devm) (k : B256) :
    (afterSload s b k).state = b.state := by
  unfold afterSload
  split <;> rfl

theorem scratchSize {i : Nat} {w : B256} (lo : i+32 ≤ M.size) :
    (M.write i w.toBytes).size = M.size := by
  rw [Mem.size_write_word_at,ite_eq_left lo]

theorem scratchFrame {u v : B256} (space : Room M f n) (lo : 96 ≤ M.size) :
    let m := (M.write 0 u.toBytes).write 32 v.toBytes
    m.size = M.size ∧ Room m f n ∧ Keeps M m f := by
  obtain ⟨wf,fp,a,z⟩ := space
  dsimp only
  refine ⟨?_,⟨by mem_disch,?_,a,z⟩,?_⟩
  · rw [scratchSize,scratchSize] <;> first | omega | (rw [scratchSize] <;> omega)
  · mem_simp
    exact fp
  · intro j low high
    unfold mword; mem_simp

theorem scratchHash (m : Mem) (x y : Nat) :
    Bytes.keccak (((m.write 0 (Nat.toB256 x).toBytes).write 32 (Nat.toB256 y).toBytes).read 0 64).1 =
      Nat.toB256 (mapSlot x y) := by
  rw [keccak_eq,scratch]

def profileBuffer (s : Sevm) (b : Devm) (M : Mem) (f id : Nat) :=
  let w := sto b s.currentTarget
  let k := mapSlot id 4
  let mask := 2^160-1
  let m := M.write 64 (Nat.toB256 (f+192)).toBytes
  let m := m.write f (Nat.toB256 (mask &&& w k)).toBytes
  let m := m.write (f+32) (Nat.toB256 (w (k+1))).toBytes
  let m := m.write (f+64) (Nat.toB256 (mask &&& w (k+2))).toBytes
  let m := m.write (f+96) (Nat.toB256 (w (k+3))).toBytes
  let m := m.write (f+128) (Nat.toB256 (w (k+4))).toBytes
  m.write (f+160) (Nat.toB256 (if ¬(255 &&& w (k+5)) % 2^256 = 0 then 1 else 0)).toBytes

theorem profileFrame (s : Sevm) (b : Devm) (id : Nat) (space : Room M f (192+n)) :
    let m := profileBuffer s b M f id
    Room m (f+192) n ∧ Keeps M m f ∧ Config.ProfileAt m f (evmProfile s b id) := by
  obtain ⟨wf,fp,lo,hi⟩ := space
  have slot (i : Nat) : words s b (i % 2^256) = words s b i := by
    unfold words sto
    rw [toB256_mod]
  have mask (i : Nat) : (2^160-1) &&& i = i % 2^160 := by rw [Nat.and_comm,and_low_mask]
  have flag (i : Nat) : (255 &&& i) % 2^256 = i % 256 := by
    rw [Nat.and_comm,and_8,Nat.mod_eq_of_lt (by omega : i % 2^8 < 2^256)]
    rfl
  have value (i : Nat) : words s b i % 2^256 = words s b i := Nat.mod_eq_of_lt (sto_lt ..)
  dsimp only
  unfold profileBuffer
  refine ⟨⟨by mem_disch,?_,by omega,by omega⟩,?_,⟨lo,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · mem_simp
  · intro j low high
    unfold mword; mem_simp
  case refine_9 => exact Nat.mod_lt _ (by decide : 0 < 2^160)
  case refine_10 => exact Nat.mod_lt _ (by decide : 0 < 2^160)
  all_goals
    simp only [evmProfile,profiles,adapter,dependency,runtime,dependencyRuntime,parameters,oneTime,
      Field.read,atSlot,Nat.add_zero,Nat.mul_zero,Nat.pow_zero,Nat.div_one,slot,show 8*32 = 256 by decide,
      show 8*20 = 160 by decide,show 8*1 = 8 by decide,value,mask,flag,decide_eq_true_eq]
    unfold mword
    mem_simp
    rfl

private theorem wordSize {i δ : Nat} {w : B256}
    (al : M.size%32=0) (a : (i+δ)%32=0) (small : δ<32) :
    (M.write i w.toBytes).size = max M.size (i+32+δ) := by
  rw [Mem.size_write_word_at]
  split
  · omega
  rw [ceil32]
  split <;> omega

theorem profileSize {δ : Nat} (s : Sevm) (b : Devm) (id : Nat)
    (a : (f+δ)%32=0) (small : δ<32) (al : M.size%32=0) (lo : 96 ≤ M.size) :
    (profileBuffer s b M f id).size = max M.size (f+192+δ) := by
  unfold profileBuffer
  simp (disch := first | (repeat' apply write_aligned); exact al | omega) only [wordSize (δ:=δ)]
  rw [scratchSize (by omega : 64+32 ≤ M.size)]
  omega

end Blanc.Lift.FlatSafeOwner.Live
