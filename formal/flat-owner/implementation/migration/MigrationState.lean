import FlatV.CatalogSuccess
import FlatV.UpdateSuccess
import FlatV.RecoverSuccessInputs

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}

/-- A fresh implementation call may have different calldata and gas. The
storage passed on is the actual result of the preceding call, at this same
member address and on this same chain. -/
structure Continues (s : Sevm) (d : Devm) (t : Sevm) (c : Devm) : Prop where
  account : t.currentTarget = s.currentTarget
  chain : chainOf t = chainOf s
  storage : words t c = words s d

/-- Deployed code is an environmental condition at each entry. -/
structure Present (b : Devm) (p : Profile) : Prop where
  matchesCode : ProfileMatches b p
  adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256
  dep : Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256

structure Admitted (s : Sevm) (b : Devm) (id : Nat) (p : Profile) : Prop where
  gate : Gate s b id
  descriptor : evmProfile s b id = p

structure Holds (s : Sevm) (b : Devm) (z : Nat) (r : RowData) (p : Profile) : Prop where
  width : z < 2^128
  live : lookupData (words s b) z = r
  manage : r.rights.testBit 0 = true
  admitted : Admitted s b r.id p

theorem Admitted.resume (a : Admitted s d id p) (h : Continues s d t c) :
    Admitted t c id p := by
  have w : sto c t.currentTarget = sto d s.currentTarget := h.storage
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [w]; exact a.gate.admitted
  · rw [w]; exact a.gate.unretired
  · unfold evmProfile; rw [h.storage]; exact a.descriptor

theorem Admitted.enabled (a : Admitted s b id p) (codeAt : Present b p) :
    Enabled s b id := by
  obtain ⟨gate,rfl⟩ := a
  exact ⟨gate,codeAt.matchesCode,codeAt.adapter,codeAt.dep⟩

theorem Admitted.keep {outside : Nat → Prop} (a : Admitted s b id p)
    (same : ∀ j, outside j → words s d j = words s b j)
    (era : outside 0) (onSlot : outside (mapSlot id 5)) (offSlot : outside (mapSlot id 6))
    (desc : ProfileApart id outside) : Admitted s d id p := by
  refine ⟨⟨?_,?_⟩,(profile_eq desc same).trans a.descriptor⟩
  · change words s d _ % 2^64 = words s d 0 % 2^64
    rw [same _ onSlot,same _ era]
    exact a.gate.admitted
  · change words s d _ % 256 = 0
    rw [same _ offSlot]
    exact a.gate.unretired

theorem Holds.resume (a : Holds s d z r p) (h : Continues s d t c) :
    Holds t c z r p :=
  ⟨a.width,by rw [h.storage]; exact a.live,a.manage,a.admitted.resume h⟩

theorem Holds.current (a : Holds s b z r p) :
    FreshRow s b z ∧ stored s b z = r := by
  have live := a.live
  have bit := a.manage
  unfold lookupData at live
  dsimp only at live
  split at live
  · rename_i eraEq
    split at live
    · rename_i epochEq
      exact ⟨⟨a.width,eraEq,epochEq⟩,live⟩
    · rw [← live] at bit; exact False.elim ((by decide : blank.rights.testBit 0 ≠ true) bit)
  · rw [← live] at bit; exact False.elim ((by decide : blank.rights.testBit 0 ≠ true) bit)

theorem Holds.usable (a : Holds s b z r p) (codeAt : Present b p) : CanManage s b z := by
  obtain ⟨curr,eq⟩ := a.current
  exact ⟨curr.width,curr.era,curr.epoch,by rw [eq]; exact a.manage,
    by rw [eq]; exact a.admitted.enabled codeAt⟩

theorem Holds.keep {outside : Nat → Prop} (a : Holds s b z r p)
    (sep : ManagerReads s b z outside) (same : ∀ j, outside j → words s d j = words s b j) :
    Holds s d z r p := by
  have row (i : Nat) (lt : i < 5) := same _ (sep.row i lt)
  have st : rowData (words s d) (mapSlot z 3) = rowData (words s b) (mapSlot z 3) := by
    unfold rowData
    rw [row 2 (by decide),row 4 (by decide),row 1 (by decide),row 3 (by decide)]
    rw [show words s d (mapSlot z 3) = _ from row 0 (by decide)]
    rfl
  refine ⟨a.width,?_,a.manage,?_⟩
  · unfold lookupData rowHead
    rw [st,same _ sep.era,same _ sep.head]
    exact a.live
  · have eq := a.current.2
    exact a.admitted.keep same sep.era (eq ▸ sep.admission) (eq ▸ sep.tombstone)
      (by rw [← eq]; exact sep.profile)

end Blanc.Lift.FlatSafeOwner.Live.Migration
