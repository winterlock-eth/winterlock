import FlatV.RetireVerify
import Jaune.KeccakSpec

/-! A pinned verifier has code: a built-in profile pins a runtime hash that is
neither 0 nor Keccak-256 of the empty byte string, so an address whose
`EXTCODEHASH` is that pinned hash holds nonempty code. The kernel computes
Keccak-256 of the empty string (one permutation). -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false

/-- Keccak-256 of the empty byte string, the code hash of an account without code. -/
theorem keccak_empty : Bytes.keccak [] =
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 := by
  decide +kernel

/-- No built-in profile pins the code hash of empty code. -/
theorem pinned_ne_empty (c : Nat) : Nat.toB256 (builtinProfile c).dependencyRuntime ≠ Bytes.keccak [] := by
  rw [keccak_empty]
  unfold builtinProfile
  repeat' split
  all_goals decide

/-- An address whose `EXTCODEHASH` is a built-in profile's pinned runtime hash
has nonempty code. -/
theorem pinned_code {a : Devm} {x : Adr} {c : Nat}
    (h : extHash a x = Nat.toB256 (builtinProfile c).dependencyRuntime) : (a.getCode x).toList ≠ [] := by
  intro e
  have k := hash_of_extHash h (pinned_ne_zero c)
  have sz : (a.getCode x).size = 0 := by rw [ByteArray.size_eq_length_toList, e]; rfl
  rw [sz, ByteArray.keccak_eq_fips_of_le 0 0 _ (by omega), List.drop_zero, List.take_zero,
    ← Bytes.keccak_eq_fips] at k
  exact pinned_ne_empty c k.symm

end Blanc.Lift.FlatSafeOwner.Live
