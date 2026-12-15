import FlatV.LiveEnabled

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b c : Devm} {z slot : Nat}

/-- The selected manager depends only on these storage reads and the
nonempty code at its profile addresses. -/
structure ManagerReads (s : Sevm) (b : Devm) (z : Nat) (keep : Nat → Prop) : Prop where
  era : keep 0
  row : ∀ i, i < 5 → keep (mapSlot z 3 + i)
  head : keep (headSlot (words s b 0 % 2^64) (z / 2^64) + 1)
  admission : keep (mapSlot (stored s b z).id 5)
  tombstone : keep (mapSlot (stored s b z).id 6)
  profile : ∀ i, i < 6 → keep (mapSlot (stored s b z).id 4 + i)

theorem CanManage.of_frame {safe : Nat → Prop} (mgr : CanManage s b z)
    (sep : ManagerReads s b z safe) (keep : ∀ i, safe i → words s c i = words s b i)
    (code : ∀ i, c.getCode i = b.getCode i) : CanManage s c z := by
  have era := keep _ sep.era
  have row (i : Nat) (h : i < 5) := keep _ (sep.row i h)
  have st : stored s c z = stored s b z := by
    unfold stored rowData
    rw [row 2 (by decide),row 4 (by decide),row 1 (by decide),row 3 (by decide)]
    rw [show words s c (mapSlot z 3) = _ from row 0 (by decide)]
    rfl
  have head : rowHead (words s c) z = rowHead (words s b) z := by
    unfold rowHead
    rw [era,keep _ sep.head]
  have prof : evmProfile s c (stored s b z).id = evmProfile s b (stored s b z).id := by
    have read (i : Nat) (h : i < 6) :
        atSlot (words s c) (mapSlot (stored s b z).id 4) i =
        atSlot (words s b) (mapSlot (stored s b z).id 4) i := by
      rw [atOffset,atOffset]
      exact keep _ (sep.profile i h)
    unfold evmProfile
    simp only [profiles,adapter,runtime,dependency,dependencyRuntime,parameters,oneTime,Field.read]
    simp (disch := decide) only [read]
    rfl
  refine ⟨mgr.width,by rw [st,era]; exact mgr.era,by rw [st,head]; exact mgr.epoch,
    by rw [st]; exact mgr.bit,?_⟩
  rw [st]
  refine mgr.enabled.of_reads ⟨?_,?_⟩ prof (funext code)
  · unfold words at era
    have admission := keep _ sep.admission
    unfold words at admission
    rw [admission,era]
    exact mgr.enabled.gate.admitted
  · have tomb := keep _ sep.tombstone
    unfold words at tomb
    rw [tomb]
    exact mgr.enabled.gate.unretired

/-- Only the manager's actual reads must be separate from the two
updated group slots. This includes the epoch of its own group. -/
abbrev Untouched (s : Sevm) (b : Devm) (z slot : Nat) := ManagerReads s b z (Apart slot)

theorem CanManage.survives (mgr : CanManage s b z) (sep : Untouched s b z slot)
    (effect : Effect s b c slot) (code : ∀ i, c.getCode i = b.getCode i) : CanManage s c z :=
  mgr.of_frame sep (fun i apart => effect.other i apart.1 apart.2) code

end Blanc.Lift.FlatSafeOwner.Live
