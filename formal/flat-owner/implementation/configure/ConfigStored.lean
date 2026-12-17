import FlatV.ConfigPath

/-! Decode the result of an enable. Separation compares effective storage keys,
including offsets that wrap at 2^256. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {id : Nat}

def OutsideProfile (id j : Nat) : Prop :=
  ∀ i, i < 6 → j % 2^256 ≠ (mapSlot id 4 + i) % 2^256

def Outside (id j : Nat) : Prop :=
  j % 2^256 ≠ mapSlot id 5 % 2^256 ∧ OutsideProfile id j

/-- Only the era word and the status word must avoid the writes. Distinct offsets
within the six-word profile are disjoint by arithmetic. -/
structure Separated (id : Nat) : Prop where
  era : Outside id 0
  status : OutsideProfile id (mapSlot id 5)

/-- The stored result of enabling `id`: its profile reads back as the submitted one
(a built-in profile from code), its admitted era is the era before the call, its
retirement byte and every word outside the writes are kept. -/
structure Enabled (s : Sevm) (b d : Devm) (id : Nat) : Prop where
  profile : profileWord (sto d s.currentTarget) id =
    if builtinCode id = 0 then proposed s else builtinProfile (builtinCode id)
  admitted : sto d s.currentTarget (mapSlot id 5) % 2^64 = eraWord (sto b s.currentTarget)
  retired : sto d s.currentTarget (mapSlot id 5) / 2^64 % 256 =
    sto b s.currentTarget (mapSlot id 5) / 2^64 % 256
  era : sto d s.currentTarget 0 = sto b s.currentTarget 0
  other : ∀ j, Outside id j → sto d s.currentTarget j = sto b s.currentTarget j

theorem Enabled.gate (h : Enabled s b d id)
    (unretired : sto b s.currentTarget (mapSlot id 5) / 2^64 % 256 = 0) : Gate s d id := by
  have e : eraWord (sto d s.currentTarget) = eraWord (sto b s.currentTarget) := by
    unfold eraWord
    rw [h.era]
  exact ⟨Or.inl (h.admitted.trans e.symm), h.retired.trans unretired⟩

private theorem misses {q : Profile} {w : Nat → Nat} {j : Nat} (h : OutsideProfile id j) :
    keep q id w j = w j := by
  unfold keep
  split
  · have zero := h 0 (by decide)
    rw [Nat.add_zero] at zero
    simp only [wrProfile,ite_eq_right (h 5 (by decide)),ite_eq_right (h 4 (by decide)),
      ite_eq_right (h 3 (by decide)),ite_eq_right (h 2 (by decide)),
      ite_eq_right (h 1 (by decide)),ite_eq_right zero]
  · rfl

theorem enable_other {q : Profile} {w : Nat → Nat} (j : Nat) (h : Outside id j) :
    wrEnable q id w j = w j := by
  rw [wrEnable,ite_eq_right h.1]
  exact misses h.2

private theorem offsetEq (k i j : Nat) (a : i < 6) (b : j < 6) :
    (k+i) % 2^256 = (k+j) % 2^256 ↔ i = j := by omega

private theorem offsetZero (k i : Nat) (a : i < 6) :
    k % 2^256 = (k+i) % 2^256 ↔ i = 0 := by omega

/-- The six words `_keep` writes read back as the profile. -/
theorem readBack (q : Profile) (k : Nat) (w : Nat → Nat) (ha : q.adapter < 2^160) (hr : q.runtime < 2^256)
    (hd : q.dependency < 2^160) (hdr : q.dependencyRuntime < 2^256) (hp : q.parameters < 2^256) :
    tableAt (wrProfile q k w) k = q := by
  obtain ⟨a,r,dp,dr,p,o⟩ := q
  simp only at ha hr hd hdr hp
  have byte := low_put (n := 8) (x := w (k+5)) (show (if o = true then 1 else 0) < 2^8 by split <;> decide)
  simp only [Nat.reducePow] at byte
  simp (disch := decide) only [tableAt, wrProfile, offsetEq, offsetZero, Nat.reduceEqDiff,
    ↓reduceIte, low_put ha, low_put hd, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hdr, Nat.mod_eq_of_lt hp, byte]
  cases o <;> rfl

theorem stored (adapterBound : cdw s 36 < 2^160) (dependencyBound : cdw s 100 < 2^160)
    (write : sto d s.currentTarget = wrEnable (proposed s) id (sto b s.currentTarget))
    (sep : Separated id) : Enabled s b d id := by
  have frame (j : Nat) (h : Outside id j) : sto d s.currentTarget j = sto b s.currentTarget j := by
    rw [write]
    exact enable_other j h
  have kept0 : keep (proposed s) id (sto b s.currentTarget) 0 = sto b s.currentTarget 0 := misses sep.era.2
  have keptS : keep (proposed s) id (sto b s.currentTarget) (mapSlot id 5) =
      sto b s.currentTarget (mapSlot id 5) := misses sep.status
  have eraKept : eraWord (keep (proposed s) id (sto b s.currentTarget)) = eraWord (sto b s.currentTarget) := by
    unfold eraWord
    rw [kept0]
  have status : sto d s.currentTarget (mapSlot id 5) =
      put 0 64 (sto b s.currentTarget (mapSlot id 5)) (eraWord (sto b s.currentTarget)) := by
    rw [write,wrEnable]
    rw [ite_eq_left rfl,keptS,eraKept]
  have fields := put_era (x := sto b s.currentTarget (mapSlot id 5)) (eraWord_pos (sto b s.currentTarget)).2
  refine ⟨?_,by rw [status]; exact fields.1,by rw [status]; exact fields.2,frame 0 sep.era,frame⟩
  unfold profileWord
  by_cases bc : builtinCode id = 0
  · rw [ite_eq_right (fun h => h bc), ite_eq_left bc]
    have read (i : Nat) (hi : i < 6) : sto d s.currentTarget (mapSlot id 4 + i) =
        wrProfile (proposed s) (mapSlot id 4) (sto b s.currentTarget) (mapSlot id 4 + i) := by
      rw [write,wrEnable]
      rw [ite_eq_right (Ne.symm (sep.status i hi)),keep,ite_eq_left bc]
    have r0 := read 0 (by decide)
    rw [Nat.add_zero] at r0
    have eq : tableAt (sto d s.currentTarget) (mapSlot id 4) =
        tableAt (wrProfile (proposed s) (mapSlot id 4) (sto b s.currentTarget)) (mapSlot id 4) := by
      simp only [tableAt,r0,read 1 (by decide),read 2 (by decide),read 3 (by decide),read 4 (by decide),
        read 5 (by decide)]
    rw [eq,readBack _ _ _ adapterBound (cdw_lt ..) dependencyBound (cdw_lt ..) (cdw_lt ..)]
  · rw [ite_eq_left bc, ite_eq_right bc]

/-- The ID a built-in profile's descriptor hashes to. -/
theorem builtin_hash (id : Nat) (h : builtinCode id ≠ 0) :
    profileHash (builtinProfile (builtinCode id)) = id := by
  have back := builtin_roundtrip id
  rw [ite_eq_right h] at back
  rw [← back]
  have lt := builtinCode_lt id
  generalize builtinCode id = c at h lt ⊢
  rcases c with _ | _ | _ | _ | c
  · exact absurd rfl h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · omega

end Blanc.Lift.FlatSafeOwner.Config
