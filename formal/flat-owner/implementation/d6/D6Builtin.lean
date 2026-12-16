import FlatV.D6Verifier
import FlatV.BuiltinD6

/-! The owner's in-place D6 check (code 3 of `checkBuiltin`), read against the pinned
`WotsVerifierD6` runtime: the proof slice it accepted is the reference acceptance of the
committed tree's root at the checked leaf. This is the adapter's `D6Valid` claim without the
adapter: the owner makes the same tests and calls the verifier itself. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {s : Sevm} {b : Devm}

/-- `Profiles.d6Key(root, seed)`, the key a D6 tree commits to (the D6 adapter's `keyOf`). -/
def d6Key (root seed : Nat) :=
  Hk (be 32 0x8f359b954d7f6b5f8098a59ef74dfd558e55b643f104acc44fc1bcb95b1ff781 ++
    be 32 root ++ be 32 seed)

/-- A proof accepted against this specific WOTS tree and this leaf (the adapter's `D6Valid`
with the built-in's parameter word). The root is nonzero, excluding the verifier's digit-sum
failure word. -/
def D6Leaf (key digest index height : Nat) (sig : Bytes) : Prop :=
  0 < height ∧ height ≤ 64 ∧ index < 2^height ∧ sig.length = 1240 + 24*height ∧
  ∃ root seed, root < 2^256 ∧ root ≠ 0 ∧ root % 2^64 = 0 ∧ seed < 2^128 ∧
    key = d6Key root seed ∧ sig = toU8 (be 32 root ++ be 32 seed) ++ sig.drop 64 ∧
    Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 seed index digest (sig.drop 64) = .word root

theorem takeD_add {α : Type} (l : List α) (a c : Nat) (x : α) :
    l.takeD (a+c) x = l.takeD a x ++ (l.drop a).takeD c x := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil =>
      simp only [List.takeD_nil, List.drop_nil, ← List.replicate_append_replicate]
    | cons h t =>
      rw [Nat.add_right_comm, List.takeD_succ, List.takeD_succ, ih]
      simp

theorem sliceD_add {α : Type} (l : List α) (p a c : Nat) (x : α) :
    l.sliceD p (a+c) x = l.sliceD p a x ++ l.sliceD (p+a) c x := by
  simp only [List.sliceD, takeD_add, List.drop_drop]

/-- A 32-byte calldata slice is the big-endian bytes of its word. -/
theorem slice32 (s : Sevm) (p : Nat) :
    s.data.sliceD p 32 0 = toU8 (be 32 (Bytes.toB256 (s.data.sliceD p 32 0)).toNat) := by
  rw [toNat_toB256_of_le (by rw [sliceD_length])]
  conv_lhs => rw [eq_be_toNat (s.data.sliceD p 32 0), sliceD_length]

theorem d6_leaf {dep key digest idx height ptr len : B256}
    (asked : D6Asked s b dep key digest idx height ptr len)
    (code : b.getCode dep.toAdr = WotsVerifierD6.code)
    (ordinary : s.benvStat.rules.isPrecomp dep.toAdr = false)
    (small : ptr.toNat + 64 < 2^256) :
    D6Leaf key.toNat digest.toNat (idx.toNat % 2^64) (height.toNat % 256)
      (s.data.sliceD ptr.toNat len.toNat 0) := by
  obtain ⟨depth,index,length,seedB,rootNZ,aligned,keyEq,⟨out,answer,long,first,_⟩⟩ := asked
  have zp : Nat.toB256 0 + ptr = ptr := by
    rw [← toB256_toNat ptr, add_eq, Nat.zero_add]
  have p32 : (Nat.toB256 32 + ptr).toNat = ptr.toNat + 32 := by
    conv_lhs => rw [← toB256_toNat ptr]
    rw [add_eq, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    omega
  have p64 : (Nat.toB256 64 + ptr).toNat = ptr.toNat + 64 := by
    conv_lhs => rw [← toB256_toNat ptr]
    rw [add_eq, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [zp] at rootNZ aligned keyEq first
  set h := height.toNat % 256 with hh
  set L := h * 24 + 1176 with hL
  have hl : len.toNat = 64 + L := by
    rw [length, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  set root := (Sevm.dataWord s ptr).toNat with hroot
  set seed := (Sevm.dataWord s (Nat.toB256 32 + ptr)).toNat with hseed
  have sig : s.data.sliceD ptr.toNat len.toNat 0 =
      toU8 (be 32 root ++ be 32 seed) ++ s.data.sliceD (ptr.toNat + 64) L 0 := by
    rw [hl, show 64 + L = 32 + (32 + L) by omega, sliceD_add, sliceD_add, toU8_append,
      List.append_assoc, show ptr.toNat + 32 + 32 = ptr.toNat + 64 by omega]
    congr 1
    · rw [slice32]
      rfl
    · congr 1
      rw [slice32, hseed, Sevm.dataWord, p32]
  have drop : (s.data.sliceD ptr.toNat len.toNat 0).drop 64 = s.data.sliceD (ptr.toNat + 64) L 0 := by
    rw [sig, List.drop_left' (by rw [toU8_length, List.length_append, be_length, be_length])]
  have seedMask : (Sevm.dataWord s (Nat.toB256 32 + ptr) &&&
      Nat.toB256 340282366920938463463374607431768211455) = Nat.toB256 seed := by
    rw [low128, Nat.mod_eq_of_lt seedB]
  have input : d6Input s (Sevm.dataWord s (Nat.toB256 32 + ptr)) idx digest ptr L =
      D6Profile.verifierInput seed (idx.toNat % 2^64) digest.toNat (s.data.sliceD (ptr.toNat + 64) L 0) := by
    unfold d6Input D6Profile.verifierInput
    rw [seedMask, low64, p64, sliceD_length]
    conv_lhs => rw [← toB256_toNat digest]
    simp only [toBytes_toB256, toU8_append, List.append_assoc, pad]
  rw [input] at answer
  have plen : (s.data.sliceD (ptr.toNat + 64) L 0).length ≤ 32768 := by
    rw [sliceD_length]
    omega
  obtain ⟨w,computed,wlt,bytes⟩ := D6Profile.verifier_of_answer code ordinary seedB
    (Nat.mod_lt _ (by decide)) (B256.toNat_lt _) plen answer
  have wroot : w = root := by
    rw [bytes, List.take_of_length_le (by rw [toU8_length, be_length]), toB256_toU8_be] at first
    rw [hroot, ← first, toNat_toB256', Nat.mod_eq_of_lt wlt]
  refine ⟨by omega, depth.2, index, ?_, root, seed, B256.toNat_lt _, ?_, aligned, seedB, ?_, ?_, ?_⟩
  · rw [hl, sliceD_length]
    omega
  · intro z
    apply rootNZ
    rw [← toB256_toNat (Sevm.dataWord s ptr), ← hroot, z]
  · rw [← keyEq, seedMask, toNat_toB256', ← toB256_toNat (Sevm.dataWord s ptr), ← hroot,
      toBytes_toB256, toBytes_toB256, ← toU8_append, ← toU8_append, kec_toU8,
      Nat.mod_eq_of_lt (Hk_lt _), d6Key, List.append_assoc]
  · rw [drop]
    exact sig
  · rw [drop, ← wroot]
    exact computed

end Blanc.Lift.FlatSafeOwner
