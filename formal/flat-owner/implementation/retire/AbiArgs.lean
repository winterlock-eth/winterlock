import FlatV.AbiWire
import FlatV.RetireCheck

/-! Read back the fixed argument words, the exact calldata slice and
only as much of the trailing zero word as rounds the slice up to 32 bytes. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem read256 (m : Mem) (i : Nat) :
    (m.read i 256).1 = (m.read i 224).1 ++ (m.read (i+224) 32).1 :=
  read_split m i 224 32

theorem read_pad {m : Mem} {i l : Nat} (wf : Mem.Wf m) :
    ((m.write i (Nat.toB256 0).toBytes).read i (pad l)).1 = List.replicate (pad l) (0 : UInt8) := by
  have le : pad l ≤ 32 := by unfold pad; omega
  rw [read_write wf, slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; exact le),
    show (Nat.toB256 0).toBytes = List.replicate 32 (0 : UInt8) by decide,
    List.take_replicate, min_eq_left le]

theorem args_bytes {s : Sevm} {m : Mem} {f l dep params key digest idx height : Nat} {ptr : B256}
    (room : Room m f abiSpace) (cap : l ≤ 32768) (address : dep < 2^160)
    (index : idx < 2^64) (depth : height < 2^8) :
    let a := encodeArgs s m (Nat.toB256 (f+36)) (Nat.toB256 dep) (Nat.toB256 params)
      (Nat.toB256 key) (Nat.toB256 digest) (Nat.toB256 idx) (Nat.toB256 height) ptr (Nat.toB256 l)
    (a.read (f+36) (256+l+pad l)).1 =
      toU8 (be 32 dep ++ be 32 params ++ be 32 key ++ be 32 digest ++
        be 32 idx ++ be 32 height ++ be 32 224 ++ be 32 l) ++ s.data.sliceD ptr.toNat l 0 ++
      List.replicate (pad l) (0 : UInt8) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold abiSpace at hi
  dsimp only
  rw [read_split, read_split _ _ 256 l,read256,read_224]
  have mask : Nat.toB256 dep &&& Nat.toB256 (2^160-1) = Nat.toB256 dep := by
    rw [and_eq,Nat.mod_eq_of_lt (by omega : dep < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt address]
  have imask : Nat.toB256 idx &&& Nat.toB256 (2^64-1) = Nat.toB256 idx := by
    rw [and_eq,Nat.mod_eq_of_lt (by omega : idx < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^64-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt index]
  have hmask : Nat.toB256 height &&& Nat.toB256 255 = Nat.toB256 height := by
    rw [and_eq,Nat.mod_eq_of_lt (by omega : height < 2^256),
      Nat.mod_eq_of_lt (by decide : 255 < 2^256),and_8,Nat.mod_eq_of_lt depth]
  rw [encodeArgs_eq]
  dsimp only
  rw [mask,imask,hmask]
  onorm
  simp only [Nat.add_assoc,Nat.reduceAdd,show 256+(l+(f+36)) = f+(36+(256+l)) by omega]
  simp (disch := mem_disch) only [read_pad,read_write_word,read_write_self,read_write_disj,
    toU8_append,List.append_assoc]

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.args_bytes
