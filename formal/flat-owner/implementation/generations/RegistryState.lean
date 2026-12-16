import FlatV.RowLaw
import FlatV.ConfigStored
import FlatV.InitStorage

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

/-- A nonzero admission identifies the exact profile `_profile(id)` returns,
even after a subsequent retirement or reset. A built-in profile comes from code;
any other from its six stored words. -/
def Registered (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  words s b (mapSlot id 5) % 2^64 ≠ 0 → profileHash (profileWord (words s b) id) = id

def ProfileApart (id : Nat) (apart : Nat → Prop) : Prop :=
  ∀ i, i < 6 → apart (mapSlot id 4+i)

theorem profile_eq {s : Sevm} {b d : Devm} {id : Nat} {apart : Nat → Prop}
    (away : ProfileApart id apart)
    (keep : ∀ j, apart j → words s d j = words s b j) :
    profileWord (words s d) id = profileWord (words s b) id := by
  have eq (i : Nat) (small : i < 6) := keep _ (away i small)
  have e0 := eq 0 (by decide)
  rw [Nat.add_zero] at e0
  unfold profileWord tableAt
  rw [e0,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),eq 5 (by decide)]

theorem Registered.keep {s : Sevm} {b d : Devm} {id : Nat} {apart : Nat → Prop}
    (pre : Registered s b id) (away : ProfileApart id apart) (adm : apart (mapSlot id 5))
    (keep : ∀ j, apart j → words s d j = words s b j) : Registered s d id := by
  unfold Registered
  rw [keep _ adm,profile_eq away keep]
  exact pre

/-- After creation no status word is written: every ID whose status word is
not slot 0 is registered. -/
theorem Init.registered_at {s : Sevm} {d : Devm} {id : Nat}
    (w : _root_.Blanc.Lift.Init.Member.Written s d) (away : mapSlot id 5 % 2^256 ≠ 0) :
    Registered s d id := by
  intro admitted
  unfold words at admitted
  rw [w, ite_eq_right away, Nat.zero_mod] at admitted
  exact absurd rfl admitted

/-- The gate proves admission in the current era (at least one) or the
genesis profile's implicit admission in era one, so the registration invariant
applies to the actual inspected ID. -/
theorem Registered.inspection {s : Sevm} {b : Devm} {c : Codec} {r : Agile.Row} {i : Inspection s b r}
    (pre : Registered s b (rowView s i.state (rowId r)).id) (hash : c.slot = mapSlot) :
    profileHash (inspectedProfile c i) = (rowView s i.state (rowId r)).id := by
  unfold inspectedProfile
  have pw : profileOf c (words s b) (rowView s i.state (rowId r)).id =
      profileWord (words s b) (rowView s i.state (rowId r)).id := (profileWord_eq hash b _ _).symm
  rw [pw]
  have adm := i.gate.admitted
  rw [sto_state i.same] at adm
  rcases adm with era | ⟨_,genesis⟩
  · apply pre
    unfold words
    rw [era]
    exact Nat.ne_of_gt (eraWord_pos _).1
  · rw [genesis]
    unfold profileWord
    rw [ite_eq_left (by decide : builtinCode lsfId ≠ 0)]
    exact Config.builtin_hash _ (by decide)

theorem Registered.environment {s : Sevm} {b : Devm} {c : Codec} {r : Agile.Row} {e : Agile.Env}
    {i : Inspection s b r}
    (pre : Registered s b (rowView s i.state (rowId r)).id) (hash : c.slot = mapSlot)
    (digest : e.digest (profileDescriptor (inspectedProfile c i)) =
      descriptorHash (profileDescriptor (inspectedProfile c i)))
    (observe : ∀ v, (rowView s i.state (rowId r)).id = Agile.ident v →
      e.observe v = observeProfile i.state (rowView s i.state (rowId r)).id (inspectedProfile c i)) :
    ProfileEnvironment c e i :=
  ⟨pre.inspection hash,digest,observe⟩

end Blanc.Lift.FlatSafeOwner
