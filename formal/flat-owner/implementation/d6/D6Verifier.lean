import Joint.Callee
import WotsEvm.Main
import OwnerEvm.Norm

/-! The adapter calls the proved D6 runtime with the public seed and a
dynamic signature. The final ABI padding is outside the signature. -/
namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 850000

def verifierInput (seed index digest : Nat) (proof : Bytes) : Bytes :=
  toU8 (be 4 0x1a926dff ++ be 32 0x1af00000418 ++ be 32 seed ++ be 32 index ++
    be 32 digest ++ be 32 160 ++ be 32 proof.length) ++ proof ++
  List.replicate ((32 - proof.length % 32) % 32) 0

variable {s : Sevm} {seed index digest root : Nat} {proof out : Bytes}
    {child : Sevm} {pre : Devm} {dep : Adr}

private theorem read {k x : Nat} {rest : Bytes} (hk : k < 2^256) (hx : x < 2^256)
    (data : s.data.drop k = toU8 (be 32 x) ++ rest) :
    WotsEvm.cdWord s k = x ∧ s.data.drop (k+32) = rest := by
  have n : (toU8 (be 32 x)).length = 32 := by rw [toU8_length,be_length]
  constructor
  · rw [WotsEvm.cdWord,dataWord_eq,Nat.mod_eq_of_lt hk,toNat_toB256',Nat.mod_eq_of_lt (cdw_lt ..)]
    unfold cdw
    rw [List.sliceD,data,List.takeD_eq_take (0 : UInt8) (by simp [n]),List.take_left' n,
      ← toNat_toB256_of_le (by rw [n]),toB256_toU8_be,toNat_toB256',Nat.mod_eq_of_lt hx]
  rw [← List.drop_drop,data,List.drop_left' n]

theorem verifier_decoded (seedBound : seed < 2^128) (indexBound : index < 2^64)
    (digestBound : digest < 2^256) (bound : proof.length ≤ 32768)
    (data : s.data = verifierInput seed index digest proof) :
    WotsEvm.cdWord s 4 = 0x1af00000418 ∧ WotsEvm.cdWord s 36 = seed ∧ WotsEvm.cdWord s 68 = index ∧
    WotsEvm.cdWord s 100 = digest ∧ WotsEvm.sigOf s = proof ∧ s.data.length < 2^64 ∧
    WotsEvm.offOf s = 160 ∧ WotsEvm.lenOf s = proof.length := by
  have size : s.data.length < 2^64 := by
    rw [data]
    simp only [verifierInput,List.length_append,List.length_replicate,toU8_length,be_length]
    omega
  have head := congrArg (List.drop 4) data
  simp only [verifierInput,toU8_append,List.append_assoc] at head
  rw [List.drop_left' (by rw [toU8_length,be_length])] at head
  obtain ⟨param,tail⟩ := read (by decide) (by decide) head
  obtain ⟨sd,tail⟩ := read (by decide) (by omega) tail
  obtain ⟨idx,tail⟩ := read (by decide) (by omega) tail
  obtain ⟨msg,tail⟩ := read (by decide) digestBound tail
  obtain ⟨off,tail⟩ := read (by decide) (by decide) tail
  obtain ⟨len,tail⟩ := read (by decide) (by omega) tail
  change WotsEvm.offOf s = 160 at off
  have l : WotsEvm.lenOf s = proof.length := by rw [WotsEvm.lenOf,off]; exact len
  refine ⟨param,sd,idx,msg,?_,size,off,l⟩
  rw [WotsEvm.sigOf,off,l]
  change s.data.drop (160+36) = _ at tail
  rw [tail,List.take_left]

/-- As in Joint.World, the specification value itself fits a word. This
rules out ambiguity from truncation when the adapter compares the root. -/
private theorem result_bound (s : Sevm) : WotsEvm.resultOf s < 2^256 := by
  have fits (xs : List Nat) : WotsEvm.p6.trunc (WotsEvm.p6.hash WotsEvm.Hk xs) < 2^256 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (WotsEvm.keccakWords_lt xs)
  have path (seed idx : Nat) (sibs : List Nat) :
      ∀ l x, x < 2^256 → Wots.climb WotsEvm.Hk WotsEvm.p6 seed idx l x sibs < 2^256 := by
    induction sibs with
    | nil => exact fun _ _ small => small
    | cons a rest ih =>
      intro l x _
      rw [Wots.climb]
      apply ih
      split <;> exact fits _
  unfold WotsEvm.resultOf
  split
  · exact path _ _ _ _ _ (fits _)
  decide

/-- An answer from the pinned ordinary verifier is exactly its reference
root. A zero answer remains possible when the digit sum is wrong. -/
theorem verifier_of_answer (code : pre.getCode dep = WotsVerifierD6.code)
    (ordinary : child.benvStat.rules.isPrecomp dep = false)
    (seedBound : seed < 2^128) (indexBound : index < 2^64) (digestBound : digest < 2^256)
    (bound : proof.length ≤ 32768)
    (answer : StaticAnswered child pre dep (verifierInput seed index digest proof) out) :
    ∃ root, Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 seed index digest proof = .word root ∧
      root < 2^256 ∧ out = toU8 (be 32 root) := by
  have plain : getDelegatedCodeAddress (pre.getCode dep) = none := by
    have size : WotsVerifierD6.code.size ≠ 23 := by decide +kernel
    rw [code]
    unfold getDelegatedCodeAddress
    rw [ite_eq_right (fun valid => size valid.1)]
  obtain ⟨msg,image,data,_,post,⟨run⟩,returned⟩ := Joint.StaticAnswered.run answer plain ordinary
  obtain ⟨param,sd,idx,md,sig,short,_⟩ :=
    verifier_decoded (s := initSevm msg) seedBound indexBound digestBound bound data
  have issued := WotsEvm.checked (sevm := initSevm msg) (image.trans code) ⟨rfl,rfl⟩ short run
  obtain ⟨w,ok,output⟩ := WotsEvm.returns (sevm := initSevm msg) WotsEvm.Hk rfl
    (image.trans code) ⟨rfl,rfl⟩ short run
  have exactValue : w = WotsEvm.resultOf (initSevm msg) := by
    have eq := ok.symm.trans (WotsEvm.spec_value issued)
    injection eq
  rw [param,sd,idx,md,sig] at ok
  exact ⟨w,ok,exactValue.symm ▸ result_bound _,returned.symm.trans (output.trans (toBytes_toB256 w))⟩

theorem verify_root (code : pre.getCode dep = WotsVerifierD6.code)
    (ordinary : child.benvStat.rules.isPrecomp dep = false)
    (seedBound : seed < 2^128) (indexBound : index < 2^64) (digestBound : digest < 2^256)
    (bound : proof.length ≤ 32768) (word : root < 2^256)
    (answer : StaticAnswered child pre dep (verifierInput seed index digest proof) (toU8 (be 32 root))) :
    Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 seed index digest proof = .word root := by
  obtain ⟨w,ok,small,bytes⟩ := verifier_of_answer code ordinary seedBound indexBound digestBound bound answer
  have same := congrArg (fun x => x.toB256.toNat) bytes
  simp only [toB256_toU8_be,toNat_toB256',Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt word] at same
  rw [same]
  exact ok

end Blanc.Lift.D6Profile
