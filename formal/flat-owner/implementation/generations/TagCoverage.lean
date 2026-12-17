import FlatV.TagInit

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {d : Devm} {reads : Agile.Row → Scheme → Prop}

/-- Only the mapping slot function affects these three bounds. A new
codec can change the plan and stamps without invalidating the bounds. -/
def Watched (reads : Agile.Row → Scheme → Prop) (w : Flat.Storage.Words) : Prop :=
  ∀ r v, reads r v → ∀ c : Codec, c.slot = mapSlot → Tags c w r v

/-- The member's creation establishes the bounds for every read whose words
are not slot 0. -/
theorem Watched.initial {pk : Nat} {head : Nat → Local.Group → Nat}
    (w : _root_.Blanc.Lift.Init.Member.Written s d) (started : s.benvStat.time.toNat % 2^64 ≠ 0)
    (blank : ∀ g, head g ⟨0, []⟩ = 0) (away : ∀ r v, reads r v → _root_.Blanc.Lift.Init.Member.Away r v) :
    Watched reads (sto d s.currentTarget) := by
  intro r v read c hash
  exact (Init.tags (pk := pk) w started (blank r.group) (away r v read)).transport hash

/-- Choose just the (era, group) pairs to be inspected in later resets.
Each unstarted group needs two words. -/
def Future (heads : Nat → Nat → Prop) (w : Flat.Storage.Words) : Prop :=
  ∀ n g, heads n g → eraOf w < n → ∀ i, i < 2 → w (headSlot n g + i) = 0

def Away (heads : Nat → Nat → Prop) (n : Nat) (apart : Nat → Prop) : Prop :=
  ∀ t g, heads t g → n < t → ∀ i, i < 2 → apart (headSlot t g + i)

/-- After creation (era one) every word but slot 0 is zero. -/
theorem Future.initial {heads : Nat → Nat → Prop} (w : _root_.Blanc.Lift.Init.Member.Written s d)
    (sep : Away heads 1 (fun j => j % 2^256 ≠ 0)) : Future heads (sto d s.currentTarget) := by
  obtain ⟨e,_,_,_⟩ := _root_.Blanc.Lift.Init.Member.first_fields w
  have one : eraOf (sto d s.currentTarget) = 1 := by
    have e0 : era.read (sto d s.currentTarget) = 0 := e.trans rfl
    simp only [eraOf, e0, ↓reduceIte]
  intro t g pair later i hi
  rw [one] at later
  rw [w, ite_eq_right (sep t g pair later i hi)]

theorem Future.keep {heads : Nat → Nat → Prop} {w w' : Flat.Storage.Words} (pre : Future heads w)
    (grows : eraOf w ≤ eraOf w') {apart : Nat → Prop} (sep : Away heads (eraOf w') apart)
    (same : ∀ i, apart i → w' i = w i) : Future heads w' := by
  intro t g pair later i hi
  exact (same _ (sep t g pair later i hi)).trans (pre _ _ pair (lt_of_le_of_lt grows later) i hi)

end Blanc.Lift.FlatSafeOwner
