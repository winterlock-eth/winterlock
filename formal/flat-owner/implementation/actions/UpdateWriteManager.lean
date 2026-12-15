import FlatV.UpdateWriteInstall
import FlatV.LivePreserve
import FlatV.RegistryState
import FlatV.EditLive

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm
open Edit (HeadUpdate DatedFields installHead epochAt)
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b c u : Devm} {z target id value oldRoot : Nat} {fields : Nat → Nat}

def OutsideRow (target j : Nat) : Prop :=
  (∀ i, i < 5 → j % 2^256 ≠ (mapSlot target 3+i) % 2^256) ∧
  j % 2^256 ≠ mapSlot target 7 % 2^256

def Outside (target : Nat) (w : Nat → Nat) (j : Nat) : Prop :=
  let k := installHead target w
  j % 2^256 ≠ k % 2^256 ∧ j % 2^256 ≠ (k+1) % 2^256 ∧ OutsideRow target j

/-- Only the manager's actual reads need to avoid the changed slots.
Its group counter word may be the one whose write count was just advanced. -/
structure SafeProfile (target : Nat) (w : Nat → Nat) (id : Nat) : Prop where
  apart : ∀ i, i < 5 → (mapSlot target 3+i)%2^256 ≠ mapSlot target 7%2^256
  era : Outside target w 0
  admission : Outside target w (mapSlot id 5)
  tombstone : Outside target w (mapSlot id 6)
  profile : ProfileApart id (Outside target w)
  counters : OutsideRow target (installHead target w + 1)

structure SafeOther (s : Sevm) (b : Devm) (target z : Nat) : Prop where
  profile : SafeProfile target (words s b) (stored s b z).id
  row : ∀ i, i < 5 → Outside target (words s b) (mapSlot z 3+i)
  head : z / 2^64 ≠ target / 2^64 → Outside target (words s b) (installHead z (words s b)+1)

theorem SafeOther.preserved (ok : SafeOther s b target z) (pr : Preserves b u) :
    SafeOther s u target z := by
  have row : stored s u z = stored s b z := by unfold stored; rw [pr.words_eq]
  constructor
  · rw [row,pr.words_eq]; exact ok.profile
  · rw [pr.words_eq]; exact ok.row
  · rw [pr.words_eq]; exact ok.head

private theorem keep (head : HeadUpdate target fields (words s b) (words s c))
    (other : ∀ j, OutsideRow target j → words s u j = words s c j) :
    ∀ j, Outside target (words s b) j → words s u j = words s b j :=
  fun j away => (other j away.2.2).trans (head.other j away.1 away.2.1)

private theorem active (head : HeadUpdate target fields (words s b) (words s c))
    (other : ∀ j, OutsideRow target j → words s u j = words s c j)
    (code : ∀ a, u.getCode a=b.getCode a)
    (enabled : Enabled s b id) (safe : SafeProfile target (words s b) id) :
    Enabled s u id := by
  have same := keep head other
  refine enabled.of_reads ⟨?_,?_⟩ (profile_eq safe.profile same) (funext code)
  · change words s u _ % 2^64 = words s u 0 % 2^64
    rw [same _ safe.admission,same _ safe.era]
    exact enabled.gate.admitted
  · change words s u _ % 256 = 0
    rw [same _ safe.tombstone]
    exact enabled.gate.unretired

private theorem counter (head : HeadUpdate target fields (words s b) (words s c))
    (other : ∀ j, OutsideRow target j → words s u j = words s c j)
    (safe : SafeProfile target (words s b) id) :
    rowHead (words s u) target = epochAt target (words s b) := by
  change words s u (headSlot (words s u 0 % 2^64) (target / 2^64) + 1) % 2^64 = _
  rw [keep head other _ safe.era]
  change words s u (installHead target (words s b) + 1) % 2^64 = _
  rw [other _ safe.counters]
  exact head.epoch

/-- A new manager, including the root created by reset, is read from the
written row. No manager status for the old contents of this row is needed. -/
theorem targetManager (head : HeadUpdate target fields (words s b) (words s c))
    (written : DatedFields s c u target fields value (epochAt target (words s b)) oldRoot)
    (code : ∀ a, u.getCode a=b.getCode a) (width : target < 2^128)
    (bit : (fields 160).testBit 0 = true)
    (enabled : Enabled s b (fields 0)) (safe : SafeProfile target (words s b) (fields 0)) :
    CanManage s u target := by
  have other : ∀ j, OutsideRow target j → words s u j = words s c j := fun j h => written.other j h.1 h.2
  have row := written.readBack safe.apart
  change stored s u target = _ at row
  refine ⟨width,?_,?_,?_,?_⟩
  · rw [row,other _ safe.era.2.2]; rfl
  · rw [row]; exact counter head other safe
  · rw [row]; exact bit
  · rw [row]; exact active head other code enabled safe

/-- Deletion and installation leave a separate manager usable, even if
the edited row and survivor share a group. The epoch is unchanged. -/
theorem otherManagerCleared (head : HeadUpdate target fields (words s b) (words s c))
    (other : ∀ j, OutsideRow target j → words s u j = words s c j)
    (code : ∀ a, u.getCode a=b.getCode a)
    (mgr : CanManage s b z) (sep : SafeOther s b target z) :
    CanManage s u z := by
  have same := keep head other
  have row (i : Nat) (h : i < 5) := same _ (sep.row i h)
  have st : stored s u z = stored s b z := by
    unfold stored rowData
    rw [row 2 (by decide),row 4 (by decide),row 1 (by decide),row 3 (by decide)]
    rw [show words s u (mapSlot z 3) = _ from row 0 (by decide)]
    rfl
  have epoch : rowHead (words s u) z = rowHead (words s b) z := by
    by_cases eq : z / 2^64 = target / 2^64
    · unfold rowHead
      rw [eq]
      exact counter head other sep.profile
    unfold rowHead
    rw [same _ sep.profile.era]
    have unchanged := same _ (sep.head eq)
    unfold installHead at unchanged
    rw [unchanged]
  refine ⟨mgr.width,?_,?_,?_,?_⟩
  · rw [st,same _ sep.profile.era]; exact mgr.era
  · rw [st,epoch]; exact mgr.epoch
  · rw [st]; exact mgr.bit
  · rw [st]; exact active head other code mgr.enabled sep.profile

theorem otherManager (head : HeadUpdate target fields (words s b) (words s c))
    (written : DatedFields s c u target fields value (epochAt target (words s b)) oldRoot)
    (code : ∀ a, u.getCode a=b.getCode a)
    (mgr : CanManage s b z) (sep : SafeOther s b target z) :
    CanManage s u z :=
  otherManagerCleared head (fun j h => written.other j h.1 h.2) code mgr sep

end Blanc.Lift.FlatSafeOwner.Live.Update
