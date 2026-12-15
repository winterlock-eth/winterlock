import OwnerEvm.Norm
import OwnerEvm.Walk

/-! Read the verifier response after the compiled length and word checks. -/
namespace OwnerEvm
open Jaune Blanc Blanc.Lift

/-- A tested equality that held. -/
theorem eqCheck_ne_zero {x y : B256} (h : (x =? y) ≠ 0) : x = y := by
  by_contra hne
  apply h
  show B256.eqCheck x y = 0
  unfold B256.eqCheck
  rw [ite_eq_right hne]

/-- A tested equality that failed. -/
theorem eqCheck_eq_zero {x y : B256} (h : (x =? y) = 0) : x ≠ y := by
  intro e
  have : B256.eqCheck x y = 0 := h
  unfold B256.eqCheck at this
  rw [ite_eq_left e] at this
  exact absurd this (by decide)

/-- Two tested equalities, joined by AND, that both held. -/
theorem eqCheck_and_ne_zero {x y u v : B256} (h : ((x =? y) &&& (u =? v)) ≠ 0) : x = y ∧ u = v := by
  have h' : (B256.eqCheck x y &&& B256.eqCheck u v) ≠ 0 := h
  unfold B256.eqCheck at h'
  by_cases h1 : x = y <;> by_cases h2 : u = v
  · exact ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_right h2] at h'
    exact absurd (by decide) h'
  · rw [ite_eq_right h1, ite_eq_left h2] at h'
    exact absurd (by decide) h'
  · rw [ite_eq_right h1, ite_eq_right h2] at h'
    exact absurd (by decide) h'

/-- The length of the returned bytes, from the RETURNDATASIZE check. -/
theorem out_length {out : Bytes} {n : Nat} (hlen : out.length < 2 ^ 256) (hn : n < 2 ^ 256)
    (h : Nat.toB256 out.length = Nat.toB256 n) : out.length = n :=
  toB256_eq_of_lt hlen hn h

/-- Returned bytes of 32 that read as the word `v`. -/
theorem word_out {out : Bytes} {v : Nat} (hlen : out.length = 32) (h : Bytes.toB256 out = Nat.toB256 v) :
    out = toU8 (be 32 v) := by
  rw [← toBytes_toB256, ← h, Bytes.toBytes_toB256_of_length hlen]

end OwnerEvm
