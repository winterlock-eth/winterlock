import FlatV.ResetModel
import FlatV.ResetProof

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Edit
set_option autoImplicit false

abbrev rootHead (s : Sevm) := headSlot (cdw s 36) (heir s).group

def newStamp (s : Sevm) (b : Devm) :=
  bindHash (lookup s b 4).stamp (contextHash (domainWord s (planHash s)) (cdw s 68)
    (historyHead (heir s).group (newGroup s)) 0 1) (releaseFact s b) (acceptFact s)

/-- The opening uses the issuer stamp from before the era change. -/
def resetEvents (s : Sevm) (prior stamp authority : Nat) :=
  let ctx := contextHash (domainWord s (planHash s)) (cdw s 68)
    (historyHead (heir s).group (newGroup s)) 0 1
  beginEvents s (cdw s 36) (planHash s) ++ registration s stamp prior ctx authority (acceptFact s)

structure Untouched (s : Sevm) (j : Nat) : Prop where
  era : j % 2^256 ≠ 0
  plan : j % 2^256 ≠ 1
  admission : j % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256
  head : ∀ i, i < 2 → j % 2^256 ≠ (rootHead s+i) % 2^256
  date : j % 2^256 ≠ mapSlot (cdw s 68) 7 % 2^256
  row : ∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 68) 3+i) % 2^256

structure Effect (s : Sevm) (b d : Devm) : Prop where
  era : words s d 0 % 2^64 = cdw s 36
  plan : words s d 1 = planHash s
  admitted : words s d (mapSlot (cdw s 100) 5) % 2^64 = cdw s 36
  digest : words s d (rootHead s) = historyHead (heir s).group (newGroup s)
  epoch : words s d (rootHead s+1) % 2^64 = 0
  count : words s d (rootHead s+1) / 2^64 % 2^64 = 1
  other : ∀ j, Untouched s j → words s d j = words s b j
  key : rowData (words s d) (mapSlot (cdw s 68) 3) =
    ⟨cdw s 100, cdw s 132, 0, 0, 0, 3, newStamp s b, cdw s 36, 0⟩
  root : words s d (mapSlot (cdw s 68) 7) = dateHash (priorRoot s b) (newStamp s b) s.benvStat.number
  rootNZ : dateHash (priorRoot s b) (newStamp s b) s.benvStat.number ≠ 0
  stamp : newStamp s b ≠ 0
  logs : d.logs = b.logs ++ resetEvents s (lookup s b 4).stamp (newStamp s b) (releaseFact s b)

end Blanc.Lift.FlatSafeOwner.Reset
