import FlatV.EditDefs

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Prefix below the field, its new value and the untouched high bits. -/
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

/-- Same EVM clear-and-insert sequence for all four fields. The two
constant equalities are checked at the actual byte offset and mask. -/
theorem insert {x v i n : Nat} {m shift : Nat}
    (hx : x < 2^256) (hv : v < 2^n) (h : i+n ≤ 256)
    (mask : m = 2^n - 1)
    (scale : (Nat.toB256 256).bexp (Nat.toB256 shift) = Nat.toB256 (2^i))
    (clear : (~~~(Nat.toB256 m * (Nat.toB256 256).bexp (Nat.toB256 shift))).toNat =
      ((2^(256-(i+n))-1)*2^(i+n) ||| (2^i-1))) :
    ((Nat.toB256 m &&& Nat.toB256 v) * (Nat.toB256 256).bexp (Nat.toB256 shift) |||
      ~~~(Nat.toB256 m * (Nat.toB256 256).bexp (Nat.toB256 shift)) &&& Nat.toB256 x) =
      Nat.toB256 (put i n x v) := by
  have width : n ≤ 256 := by omega
  have hm : m < 2^256 := by have := Nat.pow_le_pow_right (by decide : 0 < 2) width; omega
  have sv : 2^i * v < 2^256 := by
    have := Nat.mul_lt_mul_of_pos_left hv (by positivity : 0 < 2^i)
    rw [← Nat.pow_add] at this
    exact this.trans_le (Nat.pow_le_pow_right (by decide) h)
  have pick : Nat.toB256 m &&& Nat.toB256 v = Nat.toB256 v := by
    rw [and_eq,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt (hv.trans_le (Nat.pow_le_pow_right (by decide) width)),
      mask,Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt hv]
  have low := Nat.mod_lt x (show 0 < 2^i by positivity)
  apply B256.toNat_inj
  rw [pick,B256.toNat_or,B256.toNat_and,clear,scale,mul_eq,toNat_toB256',Nat.mul_comm v,
    Nat.mod_eq_of_lt sv,toNat_toB256',Nat.mod_eq_of_lt hx,toNat_toB256',
    Nat.mod_eq_of_lt (put_lt hx hv h),Nat.and_comm _ x,Nat.and_or_distrib_left,and_low_mask,
    and_mask,Nat.mod_eq_of_lt (upper hx h),Nat.mul_comm (x / _),Nat.or_left_comm,
    ← Nat.two_pow_add_eq_or_of_lt low,← Nat.two_pow_add_eq_or_of_lt (combine hv low)]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
