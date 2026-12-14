import FlatV.AbiSelector

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem wire_bytes {m : Mem} {f n : Nat} {len : B256}
    (room : Room m f (abiSpace+n)) (cap : len.toNat ≤ 32768) :
    wire m (endOfArgs (Nat.toB256 (f+36)) len) =
      selectorBytes ++ (m.read (f+36) (256+len.toNat+pad len.toNat)).1 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold abiSpace at hi
  let l := len.toNat
  have bound : f+292+l+pad l < 2^256 := by unfold pad l; omega
  have size : Nat.toB256 (f+292+l+pad l) - Nat.toB256 f + Nat.toB256 (2^256-32) =
      Nat.toB256 (32+(228+l+pad l)) := by
    rw [Nat.toB256_sub_toB256 (by omega) bound,add_eq]
    apply toB256_congr
    omega
  rw [end_word f len cap]
  unfold wire prepareCall
  dsimp only
  rw [fp,size]
  let k := 228+l+pad l
  let w := ((m.read 64 32).2.write f (Nat.toB256 (32+k)).toBytes).write 64 (Nat.toB256 (f+292+l+pad l)).toBytes
  have well : Mem.Wf w := by unfold w; mem_disch
  have word : (w.read f 32).1.toB256.toNat = 32+k := by
    unfold w
    simp (disch := mem_disch) only [read_write_disj,read_write_word,toB256_toU8_be,toNat_toB256']
    unfold k
    omega
  rw [add_eq,toNat_toB256',toNat_toB256',Nat.mod_eq_of_lt (by omega : f < 2^256),
    Nat.mod_eq_of_lt (by omega : f+32 < 2^256)]
  let i := f+32
  let image := (w.read i 32).2.write i (selectorWord (w.read i 32).1).toBytes
  have length : (image.read f 32).1.toB256.toNat = 32+k := by
    unfold image i
    rw [read_write_disj (by mem_disch) (Or.inl le_rfl)]
    exact word
  change (((image.read f 32).2).read i (image.read f 32).1.toB256.toNat).1 = _
  rw [length,read_snd,read_extend]
  have result := selector_read (wf_read well i 32) i k
  change (image.read i (32+k)).1 = _ at result
  rw [result]
  unfold w i
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj]
  rw [show 28+k = 256+len.toNat+pad len.toNat by unfold k l; omega]


end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.wire_bytes
