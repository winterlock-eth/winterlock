import FlatV.D6Verifier
import FlatV.BuiltinD6
import FlatV.VerifierPayload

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

/-- A 32-byte slice is the big-endian bytes of its word. -/
theorem slice32 (l : Bytes) (p : Nat) :
    l.sliceD p 32 0 = toU8 (be 32 (Bytes.toB256 (l.sliceD p 32 0)).toNat) := by
  rw [toNat_toB256_of_le (by rw [sliceD_length])]
  conv_lhs => rw [eq_be_toNat (l.sliceD p 32 0), sliceD_length]

/-- The built-in D6 check `_verify` made in place (invoke's `D6Accepts`, code 3 of
`BuiltinAccepts`), read through the pinned runtime. -/
theorem d6_leaf {a : Devm} {dep key digest idx height : B256} {sig : Bytes}
    (acc : D6Accepts s a dep key digest idx height sig)
    (code : a.getCode dep.toAdr = WotsVerifierD6.code)
    (ordinary : s.benvStat.rules.isPrecomp dep.toAdr = false) :
    D6Leaf key.toNat digest.toNat (idx.toNat % 2^64) (height.toNat % 256) sig := by
  obtain ⟨depth,index,length,seedB,rootNZ,aligned,keyEq,⟨out,answer,long,first,_⟩⟩ := acc
  set h := height.toNat % 256 with hh
  set L := h * 24 + 1176 with hL
  set root := (sigWord sig 0).toNat with hroot
  set seed := (sigWord sig 32).toNat with hseed
  have whole : sig = sig.sliceD 0 32 0 ++ (sig.sliceD 32 32 0 ++ sig.sliceD 64 L 0) := by
    conv_lhs => rw [← sliceD_whole sig length]
    rw [show 64 + L = 32 + (32 + L) by omega, sliceD_add, sliceD_add]
  have split : sig = toU8 (be 32 root ++ be 32 seed) ++ sig.sliceD 64 L 0 := by
    conv_lhs => rw [whole]
    rw [toU8_append, List.append_assoc]
    congr 1
    · exact slice32 sig 0
    · congr 1
      exact slice32 sig 32
  have drop : sig.drop 64 = sig.sliceD 64 L 0 := by
    conv_lhs => rw [split]
    rw [List.drop_left' (by rw [toU8_length, List.length_append, be_length, be_length])]
  have seedMask : (sigWord sig 32 &&& Nat.toB256 340282366920938463463374607431768211455) =
      Nat.toB256 seed := by
    rw [low128, Nat.mod_eq_of_lt seedB]
  have blen : (sig.sliceD 64 L 0).length = L := sliceD_length ..
  have input : d6Bytes (sigWord sig 32) idx digest (sig.sliceD 64 L 0) L =
      D6Profile.verifierInput seed (idx.toNat % 2^64) digest.toNat (sig.sliceD 64 L 0) := by
    unfold d6Bytes D6Profile.verifierInput
    rw [seedMask, low64, blen]
    conv_lhs => rw [← toB256_toNat digest]
    simp only [toBytes_toB256, toU8_append, List.append_assoc, pad]
  rw [input] at answer
  have plen : (sig.sliceD 64 L 0).length ≤ 32768 := by
    rw [blen]
    omega
  obtain ⟨w,computed,wlt,bytes⟩ := D6Profile.verifier_of_answer code ordinary seedB
    (Nat.mod_lt _ (by decide)) (B256.toNat_lt _) plen answer
  have wroot : w = root := by
    rw [bytes, List.take_of_length_le (by rw [toU8_length, be_length]), toB256_toU8_be] at first
    rw [hroot, ← first, toNat_toB256', Nat.mod_eq_of_lt wlt]
  refine ⟨by omega, depth.2, index, by omega, root, seed, B256.toNat_lt _, ?_, aligned, seedB, ?_, ?_, ?_⟩
  · intro z
    apply rootNZ
    rw [← toB256_toNat (sigWord sig 0), ← hroot, z]
  · rw [← keyEq, seedMask, toNat_toB256', ← toB256_toNat (sigWord sig 0), ← hroot,
      toBytes_toB256, toBytes_toB256, ← toU8_append, ← toU8_append, kec_toU8,
      Nat.mod_eq_of_lt (Hk_lt _), d6Key, List.append_assoc]
  · rw [drop]
    exact split
  · rw [drop, ← wroot]
    exact computed

end Blanc.Lift.FlatSafeOwner
