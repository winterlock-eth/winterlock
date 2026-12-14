import FlatV.TagAdvance

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

/-- A nonzero admission identifies the exact six-word profile, even
after a subsequent retirement or reset. -/
def Registered (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  words s b (mapSlot id 5) % 2^64 ≠ 0 → profileHash (evmProfile s b id) = id

def ProfileApart (id : Nat) (apart : Nat → Prop) : Prop :=
  ∀ i, i < 6 → apart (mapSlot id 4+i)

theorem profile_eq {s : Sevm} {b d : Devm} {id : Nat} {apart : Nat → Prop}
    (away : ProfileApart id apart)
    (keep : ∀ j, apart j → words s d j = words s b j) :
    evmProfile s d id = evmProfile s b id := by
  have eq (i : Nat) (small : i < 6) := keep _ (away i small)
  simp (disch := decide) only [evmProfile,profiles,adapter,runtime,dependency,dependencyRuntime,
    parameters,oneTime,Field.read,atOffset,eq]

theorem Registered.keep {s : Sevm} {b d : Devm} {id : Nat} {apart : Nat → Prop}
    (pre : Registered s b id) (away : ProfileApart id apart) (adm : apart (mapSlot id 5))
    (keep : ∀ j, apart j → words s d j = words s b j) : Registered s d id := by
  unfold Registered
  rw [keep _ adm,profile_eq away keep]
  exact pre
end Blanc.Lift.FlatSafeOwner
