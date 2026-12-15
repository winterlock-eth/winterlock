import FlatV.Retire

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

theorem Retired.era_eq (e : Retired s b d) (sep : Apart (slotOf s b) 0) :
    era.read (words s d) = era.read (words s b) := by
  have h : words s d 0 = words s b 0 := e.writes.other 0 sep.1 sep.2
  simp only [Field.read, era, h]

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
  simp only [groupWords, hash, gen]
  simp only [groups, headEpoch, headWrites, headDigest, Field.read,
    atOffset, Nat.add_zero]
  simp only [epochOf, slotOf, headSlot, words, era, Nat.reduceMul, Nat.reducePow,
    Nat.div_one] at epoch digest count ⊢
  rw [digest]
  exact ⟨epoch,count,rfl⟩

private theorem tag_eq (e : Retired s b d) (hash : c.slot = mapSlot)
    (tag : Apart (slotOf s b) (mapSlot (rowId r) 3 + 4)) :
    rowWords c (words s d) r 4 = rowWords c (words s b) r 4 := by
  simp only [rowWords,hash,rows,atOffset]
  exact e.writes.other _ tag.1 tag.2

/-- The pre-state freshness test itself supplies the epoch bound for every
live row. Neither the number of siblings nor their credential kind matters. -/
theorem retire_live (e : Retired s b d) (hash : c.slot = mapSlot)
    (target : r.group = cdw s 36) (sep : Apart (slotOf s b) 0)
    (tag : Apart (slotOf s b) (mapSlot (rowId r) 3 + 4))
    (prior : (live c (words s b) r).isSome = true) :
    live c (words s d) r = none := by
  refine retire_invalidates c (words s b) _ r ?old (tag_eq e hash tag) ?advance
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
    (tag : Apart (slotOf s b) (mapSlot (rowId r) 3 + 4))
    (hist : rowEra.read (rowWords c (words s b) r) = era.read (words s b) →
      rowEpoch.read (rowWords c (words s b) r) ≤ headEpoch.read (groupWords c (words s b) r.group)) :
    let old := headEpoch.read (groupWords c (words s b) r.group)
    let next := Local.result (.retire old)
    let h := groupWords c (words s d) r.group
    headEpoch.read h = next.epoch ∧ headWrites.read h = next.writes.length ∧
      headDigest.read h = 0 ∧ live c (words s d) r = none ∧ next.get r.id = none := by
  have advance := e.head hash sep
  rw [← target] at advance
  refine ⟨advance.1,advance.2.1,advance.2.2,?_,rfl⟩
  have kept := tag_eq e hash tag
  by_cases same : rowEra.read (rowWords c (words s b) r) = era.read (words s b)
  · exact retire_invalidates c _ _ r (hist same) kept advance.1
  apply stale
  left
  rw [e.era_eq sep]
  simp only [rowEra,Field.read,kept] at same ⊢
  exact same

/-- No effect on the decoded credential or its registration stamp in a
different group, provided its five words and epoch do not overlap this head. -/
theorem other_group (e : Retired s b d) (hash : c.slot = mapSlot)
    (sep : Apart (slotOf s b) 0)
    (row : ∀ i, i < 5 → Apart (slotOf s b) (mapSlot (rowId r) 3 + i))
    (head : Apart (slotOf s b)
      (headSlot (era.read (words s b)) r.group + 1)) :
    live c (words s d) r = live c (words s b) r := by
  have keep : ∀ i, i < 5 → rowWords c (words s d) r i = rowWords c (words s b) r i := by
    intro i hi
    simp only [rowWords,hash,rows,atOffset]
    exact e.writes.other _ (row i hi).1 (row i hi).2
  have same : groupWords c (words s d) r.group 1 = groupWords c (words s b) r.group 1 := by
    simp only [groupWords,hash,e.era_eq sep,groups,atOffset]
    exact e.writes.other _ head.1 head.2
  simp only [live, e.era_eq sep]
  simp only [credential, rowKey, atSlot, Field.read, rowEra, rowEpoch,
    headEpoch, rowStamp, rights, scope, height, start, profile, material, Nat.zero_add,
    Nat.reducePow, Nat.reduceMod, same, keep 0 (by decide), keep 1 (by decide), keep 2 (by decide),
    keep 3 (by decide), keep 4 (by decide)]

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_live
#print axioms Blanc.Lift.FlatSafeOwner.retire_group
#print axioms Blanc.Lift.FlatSafeOwner.other_group
