import FlatV.InitCalls
import FlatV.InitDecode

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
open _root_.Blanc.Lift.FlatSafeOwner (mword)
set_option autoImplicit false
set_option maxHeartbeats 650000

def args (p : Profile) (pk : Nat) : Bytes :=
  FlatProxy.implementation.toBytes ++ (Nat.toB256 p.adapter).toBytes ++
  (Nat.toB256 p.runtime).toBytes ++ (Nat.toB256 p.dependency).toBytes ++
  (Nat.toB256 p.dependencyRuntime).toBytes ++ (Nat.toB256 p.parameters).toBytes ++
  (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes ++ (Nat.toB256 pk).toBytes

theorem args_len (p : Profile) (pk : Nat) : (args p pk).length = 256 := by
  simp only [args,List.length_append,B256.length_toBytes]

theorem creation_size (p : Profile) (pk : Nat) : (creation (args p pk)).size = 17696 := by
  have baseLen : code.data.toList.length = 3033 := by decide +kernel
  have runtime : FlatSafeOwner.code.data.toList.length = 14407 := by
    rw [Array.length_toList]
    exact FlatSafeOwner.code_size
  rw [ByteArray.size_eq_length_toList]
  simp only [creation,ByteArray.toList_eq_toList_data,List.length_append,
    baseLen,runtime,args_len]

theorem middle (a b c : Bytes) :
    (a ++ b ++ c).sliceD a.length b.length 0 = b := by
  simp only [List.sliceD]
  rw [List.append_assoc,List.drop_length_append' rfl,
    List.takeD_eq_take _ (by simp only [List.length_append,le_add_iff_nonneg_right,zero_le]),
    List.take_length_append' rfl]

theorem window (p : Profile) (pk : Nat) :
    (creation (args p pk)).sliceD 17440 256 Linst.stop.toUInt8 = args p pk := by
  have baseLen : code.data.toList.length = 3033 := by decide +kernel
  have runtime : FlatSafeOwner.code.data.toList.length = 14407 := by
    rw [Array.length_toList]
    exact FlatSafeOwner.code_size
  have eq := middle (code.data.toList ++ FlatSafeOwner.code.data.toList) (args p pk) []
  simp only [List.append_nil,List.length_append,baseLen,runtime,args_len,List.append_assoc] at eq
  rw [ByteArray.sliceD_eq]
  simp only [creation,ByteArray.toList_eq_toList_data]
  exact eq

def buf (a : Bytes) :=
  ((((Mem.empty.write 64 (Nat.toB256 128).toBytes).extend 64 32).write 128 a).write
    64 (Nat.toB256 384).toBytes)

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

theorem abi (p : Profile) (pk : Nat)
    (a : p.adapter < 2^256) (d : p.dependency < 2^256) :
    Abi (buf (args p pk)) FlatProxy.implementation p pk := by
  have wf := (Mem.wf_empty.write 64 (Nat.toB256 128).toBytes).extend 64 32
  refine ⟨(wf.write _ _).write _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,a,d⟩
  · unfold mword buf
    rw [read_write_word (wf.write _ _),toB256_toU8_be]
  · simpa only [args,List.append_assoc,List.length_append,B256.length_toBytes,List.length_nil,
      List.nil_append,List.append_nil,Nat.reduceAdd] using
      at_word ([]) ((Nat.toB256 p.adapter).toBytes ++ (Nat.toB256 p.runtime).toBytes ++ (Nat.toB256 p.dependency).toBytes ++ (Nat.toB256 p.dependencyRuntime).toBytes ++ (Nat.toB256 p.parameters).toBytes ++ (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes ++ (Nat.toB256 pk).toBytes) FlatProxy.implementation
  · simpa only [args,List.append_assoc,List.length_append,B256.length_toBytes,List.length_nil,
      List.nil_append,List.append_nil,Nat.reduceAdd] using
      at_word (FlatProxy.implementation.toBytes) ((Nat.toB256 p.runtime).toBytes ++ (Nat.toB256 p.dependency).toBytes ++ (Nat.toB256 p.dependencyRuntime).toBytes ++ (Nat.toB256 p.parameters).toBytes ++ (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes ++ (Nat.toB256 pk).toBytes) (Nat.toB256 p.adapter)
  · simpa only [args,List.append_assoc,List.length_append,B256.length_toBytes,List.length_nil,
      List.nil_append,List.append_nil,Nat.reduceAdd] using
      at_word (FlatProxy.implementation.toBytes ++ (Nat.toB256 p.adapter).toBytes) ((Nat.toB256 p.dependency).toBytes ++ (Nat.toB256 p.dependencyRuntime).toBytes ++ (Nat.toB256 p.parameters).toBytes ++ (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes ++ (Nat.toB256 pk).toBytes) (Nat.toB256 p.runtime)
  · simpa only [args,List.append_assoc,List.length_append,B256.length_toBytes,List.length_nil,
      List.nil_append,List.append_nil,Nat.reduceAdd] using
      at_word (FlatProxy.implementation.toBytes ++ (Nat.toB256 p.adapter).toBytes ++ (Nat.toB256 p.runtime).toBytes) ((Nat.toB256 p.dependencyRuntime).toBytes ++ (Nat.toB256 p.parameters).toBytes ++ (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes ++ (Nat.toB256 pk).toBytes) (Nat.toB256 p.dependency)
  · simpa only [args,List.append_assoc,List.length_append,B256.length_toBytes,List.length_nil,
      List.nil_append,List.append_nil,Nat.reduceAdd] using
      at_word (FlatProxy.implementation.toBytes ++ (Nat.toB256 p.adapter).toBytes ++ (Nat.toB256 p.runtime).toBytes ++ (Nat.toB256 p.dependency).toBytes) ((Nat.toB256 p.parameters).toBytes ++ (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes ++ (Nat.toB256 pk).toBytes) (Nat.toB256 p.dependencyRuntime)
  · simpa only [args,List.append_assoc,List.length_append,B256.length_toBytes,List.length_nil,
      List.nil_append,List.append_nil,Nat.reduceAdd] using
      at_word (FlatProxy.implementation.toBytes ++ (Nat.toB256 p.adapter).toBytes ++ (Nat.toB256 p.runtime).toBytes ++ (Nat.toB256 p.dependency).toBytes ++ (Nat.toB256 p.dependencyRuntime).toBytes) ((Nat.toB256 (if p.oneTime then 1 else 0)).toBytes ++ (Nat.toB256 pk).toBytes) (Nat.toB256 p.parameters)
  · simpa only [args,List.append_assoc,List.length_append,B256.length_toBytes,List.length_nil,
      List.nil_append,List.append_nil,Nat.reduceAdd] using
      at_word (FlatProxy.implementation.toBytes ++ (Nat.toB256 p.adapter).toBytes ++ (Nat.toB256 p.runtime).toBytes ++ (Nat.toB256 p.dependency).toBytes ++ (Nat.toB256 p.dependencyRuntime).toBytes ++ (Nat.toB256 p.parameters).toBytes) ((Nat.toB256 pk).toBytes) (Nat.toB256 (if p.oneTime then 1 else 0))
  · simpa only [args,List.append_assoc,List.length_append,B256.length_toBytes,List.length_nil,
      List.nil_append,List.append_nil,Nat.reduceAdd] using
      at_word (FlatProxy.implementation.toBytes ++ (Nat.toB256 p.adapter).toBytes ++ (Nat.toB256 p.runtime).toBytes ++ (Nat.toB256 p.dependency).toBytes ++ (Nat.toB256 p.dependencyRuntime).toBytes ++ (Nat.toB256 p.parameters).toBytes ++ (Nat.toB256 (if p.oneTime then 1 else 0)).toBytes) ([]) (Nat.toB256 pk)

end Blanc.Lift.Init.Member
