import FlatV.RetireFront
import FlatV.Layout

/-! No assumption that Keccak is injective on its entire domain. We name
the concrete word separations actually used by each lookup. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 350000

open Flat Flat.Storage
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec}

def words (s : Sevm) (b : Devm) := sto b s.currentTarget
def Apart (slot i : Nat) : Prop :=
  i % 2^256 ≠ slot % 2^256 ∧ i % 2^256 ≠ (slot + 1) % 2^256

theorem atOffset (s : Sevm) (b : Devm) (slot off : Nat) :
    atSlot (words s b) slot off = words s b (slot + off) := by
  simp only [atSlot, words, sto, toB256_mod]

/-- `era()` is the layout's era. -/
theorem eraOf_words (s : Sevm) (b : Devm) : eraOf (words s b) = eraWord (sto b s.currentTarget) := by
  simp only [eraOf, eraWord, era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.reduceMul, Nat.reducePow]

/-- The head written is the layout's head slot of the group in the current era. -/
theorem slotOf_groups (hash : c.slot = mapSlot) (s : Sevm) (b : Devm) :
    c.slot (cdw s 36) (c.slot (eraOf (words s b)) groups.slot) = slotOf s b := by
  simp only [hash, eraOf_words, slotOf, headKey, headSlot, groups]

/-- Slot 0 (era, creation time, `_rootWritten`) is not the head slot. -/
theorem Retired.slot0 (e : Retired s b d) (sep : Apart (slotOf s b) 0) : words s d 0 = words s b 0 :=
  e.writes.other 0 sep.1 sep.2

theorem Retired.era_eq (e : Retired s b d) (sep : Apart (slotOf s b) 0) :
    eraOf (words s d) = eraOf (words s b) := by
  unfold eraOf
  rw [show era.read (words s d) = era.read (words s b) by simp only [Field.read, era, e.slot0 sep]]

theorem Retired.head (e : Retired s b d) (hash : c.slot = mapSlot)
    (sep : Apart (slotOf s b) 0) :
    let g := cdw s 36
    let before := groupWords c (words s b) g
    let after := groupWords c (words s d) g
    headEpoch.read after = headEpoch.read before + 1 ∧
      headWrites.read after = 0 ∧ headDigest.read after = 0 := by
  have gen := e.era_eq sep
  have epoch := e.writes.nextEpoch
  have digest := e.writes.digest
  have count := e.writes.cleared
  simp only [groupWords, gen, slotOf_groups hash]
  simp only [headEpoch, headWrites, headDigest, Field.read, atOffset, Nat.add_zero]
  simp only [epochOf, words, Nat.reduceMul, Nat.reducePow, Nat.pow_zero, Nat.div_one] at epoch digest count ⊢
  rw [digest]
  exact ⟨epoch,count,rfl⟩

private theorem tag_eq (e : Retired s b d) (hash : c.slot = mapSlot)
    (tag : Apart (slotOf s b) (mapSlot (rowId r) 3 + 3)) :
    rowWords c (words s d) r 3 = rowWords c (words s b) r 3 := by
  simp only [rowWords,hash,rows,atOffset]
  exact e.writes.other _ tag.1 tag.2

/-- The pre-state freshness test itself supplies the epoch bound for every
live row. Neither the number of siblings nor their credential kind matters. -/
theorem retire_live (e : Retired s b d) (hash : c.slot = mapSlot)
    (target : r.group = cdw s 36) (sep : Apart (slotOf s b) 0)
    (tag : Apart (slotOf s b) (mapSlot (rowId r) 3 + 3))
    (prior : (live c (words s b) r).isSome = true) :
    live c (words s d) r = none := by
  refine retire_invalidates c (words s b) _ r ?old (e.slot0 sep) (tag_eq e hash tag) ?advance
  case advance =>
    rw [target]
    exact (e.head hash sep).1
  case old =>
    by_contra bad
    have ne := Nat.ne_of_gt (Nat.lt_of_not_ge bad)
    rw [stale c _ r (Or.inr ne)] at prior
    contradiction

/-- Refine the target group's local retirement operation. A tag from an older
era needs no bound on its epoch. In this era exclude previously unseen future
epochs, which the transition proof for enrollment will need to rule out. -/
theorem retire_group (e : Retired s b d) (hash : c.slot = mapSlot)
    (target : r.group = cdw s 36) (sep : Apart (slotOf s b) 0)
    (tag : Apart (slotOf s b) (mapSlot (rowId r) 3 + 3))
    (hist : (rowTag c (words s b) r).1 = eraOf (words s b) →
      (rowTag c (words s b) r).2 ≤ headEpoch.read (groupWords c (words s b) r.group)) :
    let old := headEpoch.read (groupWords c (words s b) r.group)
    let next := Local.result (.retire old)
    let h := groupWords c (words s d) r.group
    headEpoch.read h = next.epoch ∧ headWrites.read h = next.writes.length ∧
      headDigest.read h = 0 ∧ live c (words s d) r = none ∧ next.get r.id = none := by
  have advance := e.head hash sep
  rw [← target] at advance
  refine ⟨advance.1,advance.2.1,advance.2.2,?_,rfl⟩
  have kept := tag_eq e hash tag
  have same := e.slot0 sep
  by_cases now : (rowTag c (words s b) r).1 = eraOf (words s b)
  · exact retire_invalidates c _ _ r (hist now) same kept advance.1
  apply stale
  left
  rw [tag_kept c (words s b) (words s d) r same kept, e.era_eq sep]
  exact now

/-- `live` reads slot 0, the row's five words and the stored epoch of its group. -/
theorem live_congr (t u : Nat → Nat) (z : t 0 = u 0)
    (row : ∀ i, i < 5 → rowWords c t r i = rowWords c u r i)
    (head : headEpoch.read (groupWords c t r.group) = headEpoch.read (groupWords c u r.group)) :
    live c t r = live c u r := by
  have eras : eraOf t = eraOf u := by
    unfold eraOf
    rw [show era.read t = era.read u by simp only [Field.read, era, z]]
  have w : rootWritten.read t = rootWritten.read u := by simp only [Field.read, rootWritten, z]
  have g : genesisRow t r ↔ genesisRow u r := by simp only [genesisRow, eras, w]
  have tag : rowTag c t r = rowTag c u r := tag_kept c u t r z (row 3 (by decide))
  have f0 : material.read (rowWords c t r) = material.read (rowWords c u r) := by
    simp only [Field.read, material]
    rw [row 0 (by decide)]
  have f4 : storedProfile.read (rowWords c t r) = storedProfile.read (rowWords c u r) := by
    simp only [Field.read, storedProfile]
    rw [row 4 (by decide)]
  have two : ∀ f : Field, f.slot = 2 → f.read (rowWords c t r) = f.read (rowWords c u r) := by
    intro f h
    simp only [Field.read, h]
    rw [row 2 (by decide)]
  have cred : credential c.chain (rowWords c t r) = credential c.chain (rowWords c u r) := by
    unfold credential profileId
    rw [f0, f4, two height rfl, two scope rfl, two rights rfl, two start rfl, two builtin rfl]
  have stamp : rowStamp.read (rowWords c t r) = rowStamp.read (rowWords c u r) := by
    simp only [Field.read, rowStamp]
    rw [row 1 (by decide)]
  unfold live
  dsimp only
  rw [tag, eras, head, cred, stamp]
  by_cases gu : genesisRow u r
  · rw [ite_eq_left (g.mpr gu), ite_eq_left gu]
  · rw [ite_eq_right (mt g.mp gu), ite_eq_right gu]

/-- No effect on the decoded credential or its registration stamp in a
different group, provided its five words and epoch do not overlap this head. -/
theorem other_group (e : Retired s b d) (hash : c.slot = mapSlot)
    (sep : Apart (slotOf s b) 0)
    (row : ∀ i, i < 5 → Apart (slotOf s b) (mapSlot (rowId r) 3 + i))
    (head : Apart (slotOf s b) (headSlot (eraOf (words s b)) r.group + 1)) :
    live c (words s d) r = live c (words s b) r := by
  apply live_congr _ _ (e.slot0 sep)
  · intro i hi
    simp only [rowWords,hash,rows,atOffset]
    exact e.writes.other _ (row i hi).1 (row i hi).2
  · simp only [groupWords,hash,e.era_eq sep,groups,headEpoch,Field.read,atOffset]
    have h := e.writes.other _ head.1 head.2
    simp only [words, headSlot] at h ⊢
    rw [h]

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_live
#print axioms Blanc.Lift.FlatSafeOwner.retire_group
#print axioms Blanc.Lift.FlatSafeOwner.other_group
