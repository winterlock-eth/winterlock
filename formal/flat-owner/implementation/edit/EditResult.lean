import FlatV.EditUpdate
import FlatV.EditKey
import FlatV.EditRows

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

def acceptance (s : Sevm) : Nat :=
  if keyWord s 68 128 = 0 then factHash 2 (keyWord s 68 0) else 0

def registration (s : Sevm) (w : Nat → Nat) (plan : Nat) :=
  let issuer := lookupData w (cdw s 4)
  let context := contextHash (domainWord s plan) (cdw s 36) (writeHash s w) (oldEpoch s w) (newCount s w)
  bindHash issuer.stamp context (factHash 1 issuer.id) (acceptance s)

/-- Separate the two group writes from the subsequent row assignment.
The domain and era are loaded between those stages. -/
def Applied (s : Sevm) (b d : Devm) : Prop :=
  let w := sto b s.currentTarget
  factHash 1 (issuerKey s b).id ≠ 0 ∧
  (keyWord s 68 128 = 0 → factHash 2 (keyWord s 68 0) ≠ 0) ∧
  ∃ c, Advanced s w (sto c s.currentTarget) ∧
    registration s w (sto c s.currentTarget 1) ≠ 0 ∧
    Written s c d (mapSlot (cdw s 36) 3) 68 (registration s w (sto c s.currentTarget 1)) (oldEpoch s w)

end Blanc.Lift.FlatSafeOwner.Edit
