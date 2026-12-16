import FlatV.Forward
import FlatV.RetireHash
import Local.Interop
import FlatV.Layout

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (mword)
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- The constructor arguments: the pinned implementation and the genesis key. -/
def args (pk : Nat) : Bytes :=
  FlatProxy.implementation.toBytes ++ (Nat.toB256 pk).toBytes

theorem args_len (pk : Nat) : (args pk).length = 64 := by
  simp only [args,List.length_append,B256.length_toBytes]

theorem code_len : code.data.toList.length = 2881 := by decide +kernel

theorem creation_size (pk : Nat) : (creation (args pk)).size = 2945 := by
  rw [ByteArray.size_eq_length_toList]
  simp only [creation,ByteArray.toList_eq_toList_data,List.length_append,code_len,args_len]

theorem middle (a b c : Bytes) :
    (a ++ b ++ c).sliceD a.length b.length 0 = b := by
  simp only [List.sliceD]
  rw [List.append_assoc,List.drop_length_append' rfl,
    List.takeD_eq_take _ (by simp only [List.length_append,le_add_iff_nonneg_right,zero_le]),
    List.take_length_append' rfl]

/-- CODECOPY of the arguments reads exactly the 64 bytes after the code. -/
theorem window (pk : Nat) :
    (creation (args pk)).sliceD 2881 64 Linst.stop.toUInt8 = args pk := by
  have eq := middle code.data.toList (args pk) []
  simp only [List.append_nil,code_len,args_len] at eq
  rw [ByteArray.sliceD_eq]
  simp only [creation,ByteArray.toList_eq_toList_data]
  exact eq

/-- The last 32 code bytes, before the arguments, hold `Profiles.LEAN_SPHINCS_F`
(the genesis profile): the compiler copies this constant from code. -/
theorem code_tail : code.data.toList.drop 2849 = (Nat.toB256 Flat.Storage.lsfId).toBytes := by
  decide +kernel

/-- CODECOPY of 32 bytes at 0xb21 reads the genesis profile ID. -/
def Constant (s : Sevm) : Prop :=
  s.code.sliceD 2849 32 (Linst.toUInt8 .stop) = (Nat.toB256 Flat.Storage.lsfId).toBytes

theorem constant {s : Sevm} {pk : Nat} (image : s.code = creation (args pk)) : Constant s := by
  have split := List.take_append_drop 2849 code.data.toList
  rw [code_tail] at split
  have len : (code.data.toList.take 2849).length = 2849 := by
    rw [List.length_take,code_len]; rfl
  have eq := middle (code.data.toList.take 2849) (Nat.toB256 Flat.Storage.lsfId).toBytes (args pk)
  rw [len,B256.length_toBytes,split] at eq
  unfold Constant
  rw [image,ByteArray.sliceD_eq]
  simp only [creation,ByteArray.toList_eq_toList_data]
  exact eq

/-- Memory after the arguments are copied to 0x80 and the free pointer moved past them. -/
def buf (a : Bytes) :=
  (((Mem.empty.write 64 (Nat.toB256 128).toBytes).extend 64 32).write 128 a).write
    64 (Nat.toB256 192).toBytes

private theorem at_word (a c : Bytes) (w : B256) :
    mword (buf (a ++ w.toBytes ++ c)) (128+a.length) = w := by
  have wf := (Mem.wf_empty.write 64 (Nat.toB256 128).toBytes).extend 64 32
  unfold mword buf
  rw [read_write_disj (wf.write _ _) (.inr (by simp only [B256.length_toBytes]; omega)),
      read_write_in wf (by omega) (by simp only [List.length_append,B256.length_toBytes]; omega),
      Nat.add_sub_cancel_left]
  have eq := middle a w.toBytes c
  rw [B256.length_toBytes] at eq
  rw [eq]
  exact B256.toB256_toBytes w

/-- The two ABI words at 0x80 and 0xa0 and the free pointer 0xc0. -/
structure Abi (M : Mem) (impl : B256) (pk : Nat) : Prop where
  wf : Mem.Wf M
  free : mword M 64 = Nat.toB256 192
  implementation : mword M 128 = impl
  key : mword M 160 = Nat.toB256 pk

theorem abi (pk : Nat) : Abi (buf (args pk)) FlatProxy.implementation pk := by
  have wf := (Mem.wf_empty.write 64 (Nat.toB256 128).toBytes).extend 64 32
  refine ⟨(wf.write _ _).write _ _,?_,?_,?_⟩
  · unfold mword buf
    rw [read_write_word (wf.write _ _),toB256_toU8_be]
  · simpa only [args,List.length_nil,List.nil_append,Nat.add_zero] using
      at_word [] ((Nat.toB256 pk).toBytes) FlatProxy.implementation
  · simpa only [args,List.append_nil,B256.length_toBytes,Nat.reduceAdd] using
      at_word FlatProxy.implementation.toBytes [] (Nat.toB256 pk)

end Blanc.Lift.Init.Member
