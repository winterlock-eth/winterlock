import FlatV.RetireReceipt

/-!
The reusable manager's adapter receives ABI calldata. The underlying key
verifier receives a packed key, digest and unpadded proof. Decode those
bytes independently of any verifier and of the model's Env.verify.
-/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

def adapterDependency (input : Bytes) : Adr :=
  (Bytes.toB256 ((input.drop 4).take 32)).toAdr

def adapterPacked (input : Bytes) : Bytes :=
  let len := (Bytes.toB256 ((input.drop 228).take 32)).toNat
  (input.drop 68).take 64 ++ (input.drop 260).take len

private theorem field (a x z : Bytes) {i n : Nat} (ha : a.length = i) (hx : x.length = n) :
    ((a ++ (x ++ z)).drop i).take n = x := by
  rw [List.drop_left' ha,List.take_left' hx]

theorem adapter_dependency (p : Profile) (material digest : Nat) (sig : Bytes) :
    adapterDependency (adapterInput p material digest sig) = (Nat.toB256 p.dependency).toAdr := by
  simp only [adapterDependency,adapterInput,toU8_append,List.append_assoc]
  rw [field _ _ _ (by rw [toU8_length,be_length]) (by rw [toU8_length,be_length]),
    toB256_toU8_be]

theorem adapter_packed (p : Profile) (material digest : Nat) {sig : Bytes}
    (bound : sig.length ≤ 32768) :
    adapterPacked (adapterInput p material digest sig) =
      toU8 (be 32 material) ++ toU8 (be 32 digest) ++ sig := by
  let header := toU8 (be 4 0x4cb63b89 ++ be 32 p.dependency ++ be 32 p.parameters)
  let pair := toU8 (be 32 material) ++ toU8 (be 32 digest)
  let args := header ++ pair ++ toU8 (be 32 0 ++ be 32 0 ++ be 32 224)
  let size := toU8 (be 32 sig.length)
  let pad := List.replicate ((32 - sig.length % 32) % 32) (0 : UInt8)
  have lh : header.length = 68 := by
    simp only [header,toU8_length,List.length_append,be_length]
  have lp : pair.length = 64 := by
    simp only [pair,List.length_append,toU8_length,be_length]
  have la : args.length = 228 := by
    simp only [args,List.length_append,lh,lp,toU8_length,be_length]
  have ls : size.length = 32 := by simp only [size,toU8_length,be_length]
  have shape : adapterInput p material digest sig = args ++ (size ++ (sig ++ pad)) := by
    simp only [args,header,pair,size,pad,adapterInput,toU8_append,List.append_assoc]
  simp only [adapterPacked]
  rw [shape,field _ _ _ la ls,show size = toU8 (be 32 sig.length) from rfl,
    toB256_toU8_be,toNat_toB256',Nat.mod_eq_of_lt (by omega)]
  have l : (args ++ size).length = 260 := by rw [List.length_append,la,ls]
  rw [← List.append_assoc args size,field _ _ _ l rfl]
  simp only [args,List.append_assoc]
  rw [field _ _ _ lh lp]
  rfl

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.adapter_dependency
#print axioms Blanc.Lift.FlatSafeOwner.adapter_packed
