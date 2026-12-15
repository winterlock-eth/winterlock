import FlatV.ConfigEnableWrite

/-! Decode the result of an enable at the observed profile. Separation
compares effective storage keys, including offsets that wrap at 2^256. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {id : Nat}

def OutsideProfile (id j : Nat) : Prop :=
  ∀ i, i < 6 → j % 2^256 ≠ (mapSlot id 4+i) % 2^256

def Outside (id j : Nat) : Prop :=
  j % 2^256 ≠ mapSlot id 5 % 2^256 ∧ OutsideProfile id j

/-- Only the era, tombstone and admission words must avoid these writes.
Distinct offsets within the six-word profile are disjoint by arithmetic. -/
structure Separated (id : Nat) : Prop where
  era : Outside id 0
  tombstone : Outside id (mapSlot id 6)
  admission : OutsideProfile id (mapSlot id 5)

structure Enabled (s : Sevm) (b d : Devm) (id : Nat) : Prop where
  profile : evmProfile s d id = proposed s
  admitted : words s d (mapSlot id 5) % 2^64 = words s b 0 % 2^64
  tombstone : words s d (mapSlot id 6) = words s b (mapSlot id 6)
  era : words s d 0 = words s b 0
  other : ∀ j, Outside id j → words s d j = words s b j

theorem Enabled.gate (h : Enabled s b d id) (unretired : words s b (mapSlot id 6) % 256 = 0) :
    Gate s d id := by
  constructor
  · change words s d (mapSlot id 5) % 2^64 = words s d 0 % 2^64
    rw [h.admitted,h.era]
  · change words s d (mapSlot id 6) % 256 = 0
    rw [h.tombstone,unretired]

private theorem misses {w : Nat → Nat} {j : Nat} (h : OutsideProfile id j) :
    wrProfile s (mapSlot id 4) w j = w j := by
  have zero := h 0 (by decide)
  rw [Nat.add_zero] at zero
  simp only [wrProfile,ite_eq_right (h 5 (by decide)),ite_eq_right (h 4 (by decide)),
    ite_eq_right (h 3 (by decide)),ite_eq_right (h 2 (by decide)),
    ite_eq_right (h 1 (by decide)),ite_eq_right zero]

theorem enable_other (write : words s d = wrEnable id s (words s b)) (j : Nat)
    (h : Outside id j) : words s d j = words s b j := by
  rw [write,wrEnable,ite_eq_right h.1]
  exact misses h.2

private theorem offsetEq (k i j : Nat) (a : i < 6) (b : j < 6) :
    (k+i) % 2^256 = (k+j) % 2^256 ↔ i = j := by omega

private theorem offsetZero (k i : Nat) (a : i < 6) :
    (k+i) % 2^256 = k % 2^256 ↔ i = 0 := offsetEq k i 0 a (by decide)

theorem low_put {n x y : Nat} (lt : y < 2^n) : Edit.put 0 n x y % 2^n = y := by
  simp only [Edit.put,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.mod_one,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt lt]

theorem stored (adapterBound : cdw s 36 < 2^160) (dependencyBound : cdw s 100 < 2^160)
    (bit : cdw s 196 ≤ 1) (write : words s d = wrEnable id s (words s b))
    (sep : Separated id) : Enabled s b d id := by
  have frame := enable_other write
  refine ⟨?_,?_,frame _ sep.tombstone,frame _ sep.era,frame⟩
  · have read (i : Nat) (hi : i < 6) : words s d (mapSlot id 4+i) =
        wrProfile s (mapSlot id 4) (words s b) (mapSlot id 4+i) := by
      rw [write,wrEnable,ite_eq_right (Ne.symm (sep.admission i hi))]
    simp only [evmProfile,profiles,adapter,runtime,dependency,dependencyRuntime,
      parameters,oneTime,Field.read,atOffset,Nat.reduceMul,Nat.pow_zero,Nat.div_one]
    simp (disch := decide) only [read,wrProfile,offsetEq,offsetZero,Nat.reduceEqDiff,↓reduceIte,
      low_put adapterBound,low_put dependencyBound,low_put (by omega : cdw s 196 < 2^8),
      Nat.mod_eq_of_lt (cdw_lt ..),proposed]
  rw [write,wrEnable,ite_eq_left rfl,misses sep.era.2]
  exact low_put (Nat.mod_lt _ (by decide))

end Blanc.Lift.FlatSafeOwner.Config
