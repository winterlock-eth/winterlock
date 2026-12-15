import FlatV.AdapterForward
namespace Blanc.Lift.LeanSphincsProfile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : Sevm} {M : Mem}

private theorem field (a z : Bytes) (v : Nat) {i : Nat} (ha : a.length = i) (hv : v < 2^256) :
    Bytes.toNat ((a ++ (toU8 (be 32 v) ++ z)).sliceD i 32 0) = v := by
  have hw : (toU8 (be 32 v)).length = 32 := by rw [toU8_length,be_length]
  rw [List.sliceD,List.drop_left' ha,List.takeD_eq_take _ (by rw [List.length_append,hw]; omega),
    List.take_left' hw,← toNat_toB256_of_le hw.le,toB256_toU8_be,toNat_toB256',Nat.mod_eq_of_lt hv]

theorem canonical {p : Profile} {key digest : Nat} {sig : Bytes}
    (bound : sig.length ≤ 32768) (data : s.data = adapterInput p key digest sig) :
    cdw s 196 = 224 ∧ 260 + cdw s 228 ≤ s.data.length := by
  let header := toU8 (be 4 0x4cb63b89 ++ be 32 p.dependency ++ be 32 p.parameters ++
    be 32 key ++ be 32 digest ++ be 32 0 ++ be 32 0)
  let pos := toU8 (be 32 224)
  let tail := sig ++ List.replicate ((32 - sig.length % 32) % 32) (0 : UInt8)
  have lh : header.length = 196 := by simp only [header,toU8_length,List.length_append,be_length]
  have lp : pos.length = 32 := by simp only [pos,toU8_length,be_length]
  have repr : s.data = header ++ (pos ++ (toU8 (be 32 sig.length) ++ tail)) := by
    simp only [data,adapterInput,header,pos,tail,toU8_append,List.append_assoc]
  unfold cdw
  rw [repr]
  constructor
  · exact field _ _ _ lh (by decide)
  rw [← List.append_assoc header pos,field _ _ _ (by rw [List.length_append,lh,lp]) (by omega)]
  simp only [List.length_append,lh,lp,toU8_length,be_length,tail]
  omega

def payload (s : Sevm) (M : Mem) :=
  ((M.write 0 (Nat.toB256 (cdw s 68)).toBytes).write 32
    (Nat.toB256 (cdw s 100)).toBytes).write 64 (s.data.sliceD 260 4660 0)

private theorem fullWord (s : Sevm) (k : Nat) (span : k + 32 ≤ s.data.length) :
    toU8 (be 32 (cdw s k)) = (s.data.drop k).take 32 := by
  have eq := eq_be_toNat (s.data.sliceD k 32 0)
  rw [sliceD_length] at eq
  unfold cdw
  rw [← eq,List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega)]

theorem packed_input (wf : Mem.Wf M) (span : 260 + cdw s 228 ≤ s.data.length)
    (len : cdw s 228 = 4660) :
    (Nat.toB256 (cdw s 4)).toAdr = adapterDependency s.data ∧
    ((payload s M).read 0 4724).1 = adapterPacked s.data := by
  constructor
  · rw [adapterDependency,← fullWord s 4 (by omega),toB256_toU8_be]
  rw [adapterPacked,← fullWord s 228 (by omega),toB256_toU8_be,toNat_toB256',Nat.mod_eq_of_lt (cdw_lt s 228),len]
  rw [show 4724 = 64 + 4660 from rfl, read_split,read_64]
  unfold payload
  mem_simp
  rw [fullWord s 68 (by omega),fullWord s 100 (by omega),
    List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega)]
  rw [show 64 = 32 + 32 from rfl,List.take_add,List.drop_drop]

end Blanc.Lift.LeanSphincsProfile
#print axioms Blanc.Lift.LeanSphincsProfile.packed_input
