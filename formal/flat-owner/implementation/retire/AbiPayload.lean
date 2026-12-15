import FlatV.AbiArgs

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Canonical verifier calldata, including both one-time fields. The zero
specialization is definitionally the management payload in RetireReceipt. -/
def adapterInputAt (p : Profile) (material digest index height : Nat) (sig : Bytes) :=
  toU8 (be 4 0x4cb63b89 ++ be 32 p.dependency ++ be 32 p.parameters ++ be 32 material ++
    be 32 digest ++ be 32 index ++ be 32 height ++ be 32 224 ++ be 32 sig.length) ++ sig ++
    List.replicate ((32 - sig.length % 32) % 32) (0 : UInt8)

theorem payload_bytes {s : Sevm} {m : Mem} {f key idx height : Nat} {profile digest ptr len : B256} {p : Profile}
    (room : Room m f abiSpace) (cap : len.toNat ≤ 32768)
    (dep : (depAt m profile).1.toB256 = Nat.toB256 p.dependency)
    (params : (paramsAt m profile).1.toB256 = Nat.toB256 p.parameters)
    (address : p.dependency < 2^160)
    (index : idx < 2^64) (depth : height < 2^8) :
    payload s m profile (Nat.toB256 key) digest (Nat.toB256 idx) (Nat.toB256 height) ptr len =
      adapterInputAt p key digest.toNat idx height (s.data.sliceD ptr.toNat len.toNat 0) := by
  let base := ((paramsAt m profile).2.read 64 32).2
  have wf := room.wf
  have fp : ((paramsAt m profile).2.read 64 32).1.toB256 = Nat.toB256 f := by
    simp only [paramsAt,depAt,adapterAt,read_snd,read_extend,room.free]
  have ready : Room base f (abiSpace+0) := by
    refine ⟨?_,?_,room.low,room.high⟩
    swap
    · simp only [base,read_snd,read_extend]
      exact fp
    unfold base paramsAt depAt adapterAt
    mem_disch
  unfold payload
  dsimp only
  rw [fp,dep,params,add_eq,Nat.add_comm 36 f]
  have args := args_room (s := s) (dep := Nat.toB256 p.dependency) (params := Nat.toB256 p.parameters)
    (key := Nat.toB256 key) (digest := digest) (idx := Nat.toB256 idx) (height := Nat.toB256 height)
    (ptr := ptr) ready cap
  rw [wire_bytes args cap]
  have h := args_bytes (s := s) (params := p.parameters) (key := key) (digest := digest.toNat)
    (ptr := ptr) ready cap address index depth
  dsimp only at h
  rw [toB256_toNat,toB256_toNat] at h
  rw [h]
  simp only [adapterInputAt,sliceD_length,toU8_append,List.append_assoc,selectorBytes,pad]

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.payload_bytes
