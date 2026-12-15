import FlatV.RetireCalls
import FlatV.RetireHash
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

def epochOf (s : Sevm) (b : Devm) (slot : Nat) :=
  sto b s.currentTarget (slot + 1) % 2^64

structure Effect (s : Sevm) (b d : Devm) (slot : Nat) : Prop where
  bounded : epochOf s b slot + 1 < 2^64
  digest : sto d s.currentTarget slot = 0
  nextEpoch : epochOf s d slot = epochOf s b slot + 1
  cleared : sto d s.currentTarget (slot + 1) / 2^64 % 2^64 = 0
  padding : sto d s.currentTarget (slot + 1) / 2^128 = sto b s.currentTarget (slot + 1) / 2^128
  other : ∀ i, i % 2^256 ≠ slot % 2^256 → i % 2^256 ≠ (slot + 1) % 2^256 →
    sto d s.currentTarget i = sto b s.currentTarget i

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def clearCount : Nat :=
  115792089237316195423570985008687907852929702298719625576012656144555070980095

theorem insertEpoch {x n : Nat} (hx : x < 2^256) (hn : n < 2^64) :
    (Nat.toB256 x &&& ~~~((Nat.toB256 256).bexp (Nat.toB256 0) * Nat.toB256 18446744073709551615) |||
      (Nat.toB256 256).bexp (Nat.toB256 0) * Nat.toB256 (18446744073709551615 &&& n)) =
      Nat.toB256 (2^64 * (x / 2^64) + n) := by
  have inv : ~~~((Nat.toB256 256).bexp (Nat.toB256 0) * Nat.toB256 18446744073709551615) =
      Nat.toB256 ((2^192 - 1) * 2^64) := by decide +kernel
  have one : (Nat.toB256 256).bexp (Nat.toB256 0) = Nat.toB256 1 := by decide +kernel
  rw [inv,one,mul_eq,Nat.one_mul,Nat.and_comm 18446744073709551615 n,and_64,Nat.mod_eq_of_lt hn]
  apply B256.toNat_inj
  rw [B256.toNat_or,B256.toNat_and,toNat_toB256',toNat_toB256',toNat_toB256',toNat_toB256',
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by decide : (2^192 - 1)*2^64 < 2^256),
    and_mask, Nat.mod_eq_of_lt (by omega : x / 2^64 < 2^192),
    Nat.mul_comm (x / 2^64), Nat.mod_eq_of_lt (by omega : n < 2^256),
    ← Nat.two_pow_add_eq_or_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem eraseCount {x n : Nat} (hx : x < 2^256) (hn : n < 2^64) :
    clearCount &&& (2^64 * (x / 2^64) + n) = 2^128 * (x / 2^128) + n := by
  have lo : clearCount &&& n = n := by
    have e : n = (2^64-1) &&& n := by rw [Nat.and_comm, and_low_mask, Nat.mod_eq_of_lt hn]
    rw [e, ← Nat.and_assoc, show clearCount &&& (2^64 - 1) = 2^64 - 1 by decide]
  have hi : clearCount &&& (2^64 * (x / 2^64)) = 2^128 * (x / 2^128) := by
    have decomp : 2^64 * (x / 2^64) = (2^256-2^64) &&& x := by
      rw [Nat.and_comm, show 2^256 - 2^64 = (2^192-1)*2^64 by decide, and_mask]
      rw [Nat.mod_eq_of_lt (by omega : x / 2^64 < 2^192), Nat.mul_comm]
    rw [decomp, ← Nat.and_assoc,
      show clearCount &&& (2^256-2^64) = (2^128-1)*2^128 by decide,
      Nat.and_comm, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^128 < 2^128), Nat.mul_comm]
  rw [Nat.two_pow_add_eq_or_of_lt hn,Nat.and_or_distrib_left,hi,lo,
    ← Nat.two_pow_add_eq_or_of_lt (by omega : n < 2^128)]

end Blanc.Lift.FlatSafeOwner
