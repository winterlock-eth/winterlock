import FlatV.ConfigCalls

/-! Bit fields inside a storage word, as the compiler packs them: the profile's two
addresses and one-time byte, and the two fields of the status word. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

/-- Bits `i` to `i+n` of `x` replaced by `v`: the prefix below the field, its new value
and the untouched high bits. -/
def put (i n x v : Nat) :=
  2^(i+n) * (x / 2^(i+n)) + (2^i * v + x % 2^i)

private theorem combine {i j a b : Nat} (ha : a < 2 ^ j) (hb : b < 2 ^ i) :
    2^i * a + b < 2^(i+j) := by
  rw [Nat.pow_add]
  have lt := Nat.add_lt_add_left hb (2^i * a)
  rw [← Nat.mul_succ] at lt
  exact lt.trans_le (Nat.mul_le_mul_left _ ha)

private theorem upper {x i : Nat} (hx : x < 2^256) (h : i ≤ 256) : x / 2^i < 2^(256-i) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.pow_sub_mul_pow _ h]
  exact hx

theorem put_lt {x v i n : Nat} (hx : x < 2^256) (hv : v < 2^n) (h : i+n ≤ 256) :
    put i n x v < 2^256 := by
  have fit := combine (upper hx h) (combine hv (Nat.mod_lt x (show 0 < 2^i by positivity)))
  rwa [Nat.add_sub_of_le h] at fit

theorem low_put {n x y : Nat} (lt : y < 2^n) : put 0 n x y % 2^n = y := by
  simp only [put,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.mod_one,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt lt]

/-- Insert `v` into the low `bits` bits of `x` with the compiler's mask of the high bits. -/
theorem packLow {x v bits mask : Nat}
    (hx : x < 2^256) (hv : v < 2^bits) (h : bits ≤ 256)
    (clr : mask = (2^(256-bits)-1)*2^bits) :
    (Nat.toB256 v ||| Nat.toB256 (mask &&& x)) = Nat.toB256 (put 0 bits x v) := by
  have above : x / 2^bits < 2^(256-bits) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.pow_sub_mul_pow _ h]
    exact hx
  have word := hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have old : mask &&& x < 2^256 := Nat.lt_of_le_of_lt Nat.and_le_right hx
  apply B256.toNat_inj
  rw [B256.toNat_or,toNat_toB256',toNat_toB256',toNat_toB256',Nat.mod_eq_of_lt word,
    Nat.mod_eq_of_lt old,Nat.mod_eq_of_lt (put_lt hx hv (by omega : 0+bits ≤ 256)),
    clr,Nat.and_comm,and_mask,Nat.mod_eq_of_lt above,Nat.or_comm,Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hv]
  simp only [put,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.mod_one,Nat.add_zero]

/-- The status word's admitted era (bits 0 to 63) after an enable keeps the retirement byte. -/
theorem put_era {x v : Nat} (hv : v < 2^64) :
    put 0 64 x v % 2^64 = v ∧ put 0 64 x v / 2^64 % 256 = x / 2^64 % 256 := by
  simp only [put, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.mod_one, Nat.add_zero, Nat.reducePow] at hv ⊢
  omega

/-- The retirement byte (bits 64 to 71) set to one keeps the admitted era. -/
theorem put_retired (x : Nat) :
    put 64 8 x 1 / 2^64 % 256 = 1 ∧ put 64 8 x 1 % 2^64 = x % 2^64 := by
  simp only [put, Nat.reduceAdd, Nat.reducePow, Nat.mul_one]
  omega

end Blanc.Lift.FlatSafeOwner.Config
