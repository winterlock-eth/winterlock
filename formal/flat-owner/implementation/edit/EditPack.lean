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

/-! The packed stores of `_store` (entry 75), where solc folds each clear mask into a
constant `C` with a hole at bits `[i, i+n)`. -/

/-- Writing `v` below an aligned high part and above a low part `l`. -/
theorem or_insert {v h l i n : Nat} (hv : v < 2^n) (hl : l < 2^i) :
    v * 2^i ||| (2^(i+n) * h + l) = 2^(i+n) * h + (2^i * v + l) := by
  have e1 : 2^(i+n) * h + l = 2^i * (2^n * h) + l := by rw [Nat.pow_add, Nat.mul_assoc]
  have e2 : v * 2^i ||| 2^i * (2^n * h) = 2^i * (2^n * h + v) := by
    have e3 : 2^n * h + v = 2^n * h ||| v := Nat.two_pow_add_eq_or_of_lt hv _
    rw [e3, Nat.or_comm (2^n * h) v, Nat.mul_comm (2^i) (v ||| 2^n * h), Nat.mul_comm (2^i) (2^n * h),
      ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_or_distrib]
  rw [e1, Nat.two_pow_add_eq_or_of_lt hl, ← Nat.or_assoc, e2, ← Nat.two_pow_add_eq_or_of_lt hl,
    Nat.pow_add]
  ring

/-- A constant with a hole at bits `[i, i+n)` clears exactly those bits. -/
theorem hole {x i n C : Nat} (hx : x < 2^256) (h : i + n ≤ 256)
    (hC : C = (2^(256-(i+n))-1)*2^(i+n) ||| (2^i-1)) :
    C &&& x = 2^(i+n) * (x / 2^(i+n)) + x % 2^i := by
  subst hC
  have up := upper hx h
  have low : x % 2^i < 2^(i+n) :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.and_comm, Nat.and_or_distrib_left, and_low_mask, and_mask, Nat.mod_eq_of_lt up,
    Nat.mul_comm (x / _), ← Nat.two_pow_add_eq_or_of_lt low]

theorem toB256_or {a c : Nat} (ha : a < 2^256) (hc : c < 2^256) :
    Nat.toB256 a ||| Nat.toB256 c = Nat.toB256 (a ||| c) := by
  apply B256.toNat_inj
  rw [B256.toNat_or, toNat_toB256', toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hc)]

theorem toB256_and {a c : Nat} (ha : a < 2^256) (hc : c < 2^256) :
    Nat.toB256 a &&& Nat.toB256 c = Nat.toB256 (a &&& c) := by
  rw [and_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]

/-- `Stored` word 2: scope, start, height, rights and the built-in code over the kept top byte. -/
theorem packRow {o a c h r k : Nat} (ho : o < 2^256) (ha : a < 2^160) (hc : c < 2^64) (hh : h < 2^8)
    (hr : r < 2^8) (hk : k < 2^8) :
    (Nat.toB256 (k * 2^240) |||
      Nat.toB256 0xff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff &&&
        (Nat.toB256 (r * 2^232) |||
          (Nat.toB256 (0xffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff &&& h * 2^224) |||
            Nat.toB256 0xffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff &&&
              (Nat.toB256 (c * 2^160) ||| (Nat.toB256 (o / 2^224 % 2^32 * 2^224) ||| Nat.toB256 a))))) =
      Nat.toB256 (2^248 * (o / 2^248) + (2^240 * k + (2^232 * r + (2^224 * h + (2^160 * c + a))))) := by
  have y0 : o / 2^224 % 2^32 * 2^224 ||| a = 2^224 * (o / 2^224) + a := by
    rw [Nat.mod_eq_of_lt (by omega : o / 2^224 < 2^32), Nat.mul_comm,
      Nat.two_pow_add_eq_or_of_lt (by omega : a < 2^224)]
  rw [toB256_or (by omega) (by omega), y0]
  have y1 : c * 2^160 ||| (2^224 * (o / 2^224) + a) = 2^224 * (o / 2^224) + (2^160 * c + a) :=
    or_insert (i := 160) (n := 64) hc ha
  rw [toB256_or (by omega) (by omega), y1]
  have y2 := hole (i := 224) (n := 16) (C := 0xffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
    (x := 2^224 * (o / 2^224) + (2^160 * c + a)) (by omega) (by decide) (by decide)
  rw [toB256_and (by decide) (by omega), y2]
  have e2 : (2^224 * (o / 2^224) + (2^160 * c + a)) / 2^(224+16) = o / 2^240 := by omega
  have e3 : (2^224 * (o / 2^224) + (2^160 * c + a)) % 2^224 = 2^160 * c + a := by omega
  rw [e2, e3]
  have y3 := hole (i := 232) (n := 8) (C := 0xffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
    (x := h * 2^224) (by omega) (by decide) (by decide)
  have e4 : 2^(232+8) * (h * 2^224 / 2^(232+8)) + h * 2^224 % 2^232 = 2^224 * h := by omega
  rw [y3, e4]
  have y4 := or_insert (v := h) (h := o / 2^240) (l := 2^160 * c + a) (i := 224) (n := 16) (by omega) (by omega)
  rw [Nat.mul_comm h] at y4
  rw [toB256_or (by omega) (by omega), y4]
  have y5 : r * 2^232 ||| (2^(224+16) * (o / 2^240) + (2^224 * h + (2^160 * c + a))) =
      2^(232+8) * (o / 2^240) + (2^232 * r + (2^224 * h + (2^160 * c + a))) :=
    or_insert (i := 232) (n := 8) hr (by omega)
  rw [toB256_or (by omega) (by omega), y5]
  have y6 := hole (i := 240) (n := 8) (C := 0xff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
    (x := 2^(232+8) * (o / 2^240) + (2^232 * r + (2^224 * h + (2^160 * c + a)))) (by omega) (by decide) (by decide)
  rw [toB256_and (by decide) (by omega), y6]
  have e5 : (2^(232+8) * (o / 2^240) + (2^232 * r + (2^224 * h + (2^160 * c + a)))) / 2^(240+8) = o / 2^248 := by
    omega
  have e6 : (2^(232+8) * (o / 2^240) + (2^232 * r + (2^224 * h + (2^160 * c + a)))) % 2^240 =
      2^232 * r + (2^224 * h + (2^160 * c + a)) := by omega
  rw [e5, e6]
  have y7 : k * 2^240 ||| (2^(240+8) * (o / 2^248) + (2^232 * r + (2^224 * h + (2^160 * c + a)))) =
      2^(240+8) * (o / 2^248) + (2^240 * k + (2^232 * r + (2^224 * h + (2^160 * c + a)))) :=
    or_insert (i := 240) (n := 8) hk (by omega)
  rw [toB256_or (by omega) (by omega), y7]

/-- `Stored` word 3: era and epoch over the kept upper half. -/
theorem packCounters {o e p : Nat} (ho : o < 2^256) (he : e < 2^64) (hp : p < 2^64) :
    (Nat.toB256 (p * 2^64) |||
      (Nat.toB256 (o &&& 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000) |||
        Nat.toB256 e)) = Nat.toB256 (2^128 * (o / 2^128) + (2^64 * p + e)) := by
  have hi : o &&& 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000 = 2^128 * (o / 2^128) := by
    rw [show (0xffffffffffffffffffffffffffffffff00000000000000000000000000000000 : Nat) =
      (2^128-1)*2^128 by decide, and_mask, Nat.mod_eq_of_lt (by omega : o / 2^128 < 2^128), Nat.mul_comm]
  rw [hi, toB256_or (by omega) (by omega), ← Nat.two_pow_add_eq_or_of_lt (by omega : e < 2^128)]
  have y := or_insert (v := p) (h := o / 2^128) (l := e) (i := 64) (n := 64) hp he
  simp only [Nat.reduceAdd] at y
  rw [toB256_or (by omega) (by omega), y]

/-- Slot 0 after `_rootWritten = true`. -/
theorem packRoot {o : Nat} (ho : o < 2^256) :
    (Nat.toB256 0x100000000000000000000000000000000 |||
      Nat.toB256 (0xffffffffffffffffffffffffffffff00ffffffffffffffffffffffffffffffff &&& o)) =
      Nat.toB256 (2^136 * (o / 2^136) + (2^128 * 1 + o % 2^128)) := by
  have y := hole (i := 128) (n := 8) (C := 0xffffffffffffffffffffffffffffff00ffffffffffffffffffffffffffffffff)
    (x := o) ho (by decide) (by decide)
  have z : 1 * 2^128 ||| (2^(128+8) * (o / 2^(128+8)) + o % 2^128) =
      2^(128+8) * (o / 2^(128+8)) + (2^128 * 1 + o % 2^128) :=
    or_insert (i := 128) (n := 8) (by decide) (Nat.mod_lt _ (by decide))
  rw [y, toB256_or (by decide) (by omega), show (0x100000000000000000000000000000000 : Nat) = 1 * 2^128 by decide, z]

end Blanc.Lift.FlatSafeOwner.Edit
