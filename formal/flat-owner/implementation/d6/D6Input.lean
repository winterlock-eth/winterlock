import FlatV.AbiPayload

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : Sevm} {p : Profile} {key digest index height : Nat} {sig : Bytes}

/-- Words and dynamic region of the actual adapter call, including both WOTS fields. -/
structure Canonical (s : Sevm) (p : Profile) (key md idx depth : Nat) (sig : Bytes) : Prop where
  selector : cdw s 0 / 2^224 = 0x4cb63b89
  dependency : cdw s 4 = p.dependency
  parameters : cdw s 36 = p.parameters
  material : cdw s 68 = key
  digest : cdw s 100 = md
  index : cdw s 132 = idx
  height : cdw s 164 = depth
  offset : cdw s 196 = 224
  length : cdw s 228 = sig.length
  span : 260 + cdw s 228 ≤ s.data.length
  proof : s.data.sliceD 260 sig.length 0 = sig

private theorem selectorRead {z : Bytes} (bytes : s.data = toU8 (be 4 0x4cb63b89) ++ z) :
    cdw s 0 / 2^224 = 0x4cb63b89 := by
  have sel : s.data.sliceD 0 4 0 = toU8 (be 4 0x4cb63b89) := by
    have hs : (toU8 (be 4 0x4cb63b89)).length = 4 := by rw [toU8_length,be_length]
    rw [bytes,List.sliceD,List.drop_zero,List.takeD_eq_take _ (by rw [List.length_append,hs]; omega),
      List.take_left' hs]
  have lt := Bytes.toNat_lt (s.data.sliceD (0+4) 28 0)
  rw [sliceD_length,show 256^28 = (2:Nat)^224 by decide] at lt
  unfold cdw
  rw [List.sliceD_split _ _ 4 0 28,sel,toNat_append,sliceD_length,
    show 256^28 = (2:Nat)^224 by decide,Nat.mul_comm,Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt lt,Nat.add_zero]
  decide

private theorem read {v i : Nat} {z : Bytes}
    (bytes : s.data.drop i = toU8 (be 32 v) ++ z) (hv : v < 2^256) :
    cdw s i = v ∧ s.data.drop (i+32) = z := by
  have hw : (toU8 (be 32 v)).length = 32 := by rw [toU8_length,be_length]
  constructor
  · unfold cdw
    rw [List.sliceD,bytes,List.takeD_eq_take _ (by rw [List.length_append,hw]; omega),
      List.take_left' hw,← toNat_toB256_of_le hw.le,toB256_toU8_be,toNat_toB256',Nat.mod_eq_of_lt hv]
  rw [← List.drop_drop,bytes,List.drop_left' hw]

theorem canonical (dep : p.dependency < 2^160) (params : p.parameters < 2^256)
    (material : key < 2^256) (dig : digest < 2^256) (idx : index < 2^64) (depth : height < 2^8)
    (bound : sig.length ≤ 32768) (data : s.data = adapterInputAt p key digest index height sig) :
    Canonical s p key digest index height sig := by
  have bytes := data
  simp only [adapterInputAt,toU8_append,List.append_assoc] at bytes
  have sel := selectorRead bytes
  have rest := congrArg (List.drop 4) bytes
  rw [List.drop_left' (show (toU8 (be 4 0x4cb63b89)).length = 4 by rw [toU8_length,be_length])] at rest
  obtain ⟨de,rest⟩ := read rest (by omega)
  obtain ⟨pa,rest⟩ := read rest params
  obtain ⟨ke,rest⟩ := read rest material
  obtain ⟨di,rest⟩ := read rest dig
  obtain ⟨ix,rest⟩ := read rest (by omega)
  obtain ⟨he,rest⟩ := read rest (by omega)
  obtain ⟨off,rest⟩ := read rest (by decide)
  obtain ⟨len,rest⟩ := read rest (by omega)
  refine ⟨sel,de,pa,ke,di,ix,he,off,len,?_,?_⟩
  · rw [show cdw s 228 = sig.length from len,bytes]
    simp only [List.length_append,toU8_length,be_length]
    omega
  · change s.data.drop 260 = _ at rest
    rw [List.sliceD,rest,List.takeD_eq_take _ (by rw [List.length_append]; omega),List.take_left]

/-- The wrapper consumes exactly two words. The remaining bytes are the inner proof,
with no ABI padding included. -/
theorem Canonical.split (c : Canonical s p key digest index height sig)
    (len : sig.length = 64 + 1176 + 24*height) :
    sig = toU8 (be 32 (cdw s 260) ++ be 32 (cdw s 292)) ++ sig.drop 64 ∧
    s.data.sliceD 324 (1176+24*height) 0 = sig.drop 64 := by
  have word (i : Nat) : s.data.sliceD i 32 0 = toU8 (be 32 (cdw s i)) := by
    have eq := eq_be_toNat (s.data.sliceD i 32 0)
    rw [sliceD_length] at eq
    exact eq
  have all := c.proof
  rw [show sig.length = 64 + (1176+24*height) by omega,List.sliceD_split,
    show 64 = 32+32 from rfl,List.sliceD_split,word,word,← toU8_append] at all
  have suffix := congrArg (List.drop 64) all
  rw [List.drop_left' (by rw [toU8_length,List.length_append,be_length,be_length])] at suffix
  exact ⟨by rw [← suffix]; exact all.symm, suffix⟩

end Blanc.Lift.D6Profile
