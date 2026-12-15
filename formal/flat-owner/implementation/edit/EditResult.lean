import FlatV.EditUpdate
import FlatV.EditKey
import FlatV.EditRows

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

/-- Local collision premise for the two mappings touched by one row assignment. -/
def Apart (s : Sevm) : Prop :=
  ∀ i, i < 5 → (mapSlot (cdw s 36) 3 + i)%2^256 ≠ mapSlot (cdw s 36) 7 % 2^256

def predecessor (s : Sevm) (w : Nat → Nat) := w (mapSlot (cdw s 4) 7)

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
    DatedFields s c d (cdw s 36) (keyWord s 68) (registration s w (sto c s.currentTarget 1)) (oldEpoch s w) (predecessor s w)

/-- The issuer is read from the pre-edit storage, even if it is also
the target. The plan word is loaded after advancing the group head. -/
def installLogs (s : Sevm) (w : Nat → Nat) (plan : Nat) : List Log :=
  let issuer := lookupData w (cdw s 4)
  let ctx := contextHash (domainWord s plan) (cdw s 36) (writeHash s w) (oldEpoch s w) (newCount s w)
  let stamp := Nat.toB256 (registration s w plan)
  [installedLog s stamp (Nat.toB256 issuer.stamp) (Nat.toB256 ctx)
    (Nat.toB256 (factHash 1 issuer.id)) (Nat.toB256 (acceptance s)),
   writtenLog s (Nat.toB256 (cdw s 36)) stamp (toU8 (editKeyBytes s))]

/-- Tie the exact logs to the same intermediate state and final row.
No slot separation is assumed here. -/
def Logged (s : Sevm) (b d : Devm) (incoming : List Log) : Prop :=
  let w := sto b s.currentTarget
  ∃ c, let plan := sto c s.currentTarget 1
    Advanced s w (sto c s.currentTarget) ∧ registration s w plan ≠ 0 ∧
    DatedFields s c d (cdw s 36) (keyWord s 68) (registration s w plan) (oldEpoch s w) (predecessor s w) ∧
    d.logs = incoming ++ installLogs s w plan

end Blanc.Lift.FlatSafeOwner.Edit
