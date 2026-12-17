import FlatV.CatalogSuccess
import FlatV.UpdateSuccess
import FlatV.ConfigBridge

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}

/-- A fresh implementation call may have different calldata and gas. The
storage passed on is the actual result of the preceding call, at this same
member address and on this same chain, and the member's own code (it holds the
genesis key) is the same. -/
structure Continues (s : Sevm) (d : Devm) (t : Sevm) (c : Devm) : Prop where
  account : t.currentTarget = s.currentTarget
  chain : chainOf t = chainOf s
  storage : words t c = words s d
  self : selfCode t c = selfCode s d

/-- The key `id` is admitted in the current era and not retired, and its profile
(a built-in one from code, a configured one from its six table words) is `p`. -/
structure Admitted (s : Sevm) (b : Devm) (id : Nat) (p : Profile) : Prop where
  gate : Gate s b id
  descriptor : profileWord (words s b) id = p

/-- Row `z` reads (fresh in the current era and epoch) as `r`, has the manage
right, and its key is admitted with the profile `p`. -/
structure Holds (s : Sevm) (b : Devm) (z : Nat) (r : RowData) (p : Profile) : Prop where
  width : z < 2^128
  live : rowView s b z = r
  manage : r.rights % 2 = 1
  admitted : Admitted s b r.id p

/-- `_rowAt(z)` reads the same in the next call: same storage, owner, chain and
own code (the genesis row is computed from them). -/
theorem rowView_resume (h : Continues s d t c) (z : Nat) : rowView t c z = rowView s d z := by
  have w : sto c t.currentTarget = sto d s.currentTarget := h.storage
  have owner : ownerOf t = ownerOf s := by unfold ownerOf; rw [h.account]
  have gm : genesisMaterial t c = genesisMaterial s d := by unfold genesisMaterial; rw [h.self]
  have gs : genesisStampOf t (genesisMaterial s d) = genesisStampOf s (genesisMaterial s d) := by
    unfold genesisStampOf genesisContextOf domainWord
    rw [owner, h.chain]
  unfold rowView rawRow genesisData
  simp only [w, gm, gs]

/-- `_rowAt(z)` reads the same after a call that keeps every word the manager
check reads and the code of every account that had code. -/
theorem rowView_frame {keep : Nat → Prop} (reads : ManagerReads s b z keep)
    (same : ∀ j, keep j → sto d s.currentTarget j = sto b s.currentTarget j)
    (code : ∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) :
    rowView s d z = rowView s b z := by
  have gm : genesisMaterial s d = genesisMaterial s b := by
    unfold genesisMaterial selfCode
    rw [code _ reads.self]
  have e0 := same 0 reads.era
  have hk (i : Nat) (h : i < 5) := same _ (reads.row i h)
  have k0 := hk 0 (by decide)
  rw [Nat.add_zero] at k0
  have era : eraWord (sto d s.currentTarget) = eraWord (sto b s.currentTarget) := by
    unfold eraWord
    rw [e0]
  have epoch : storedEpoch (sto d s.currentTarget) z = storedEpoch (sto b s.currentTarget) z := by
    unfold storedEpoch
    rw [era, same _ reads.head]
  have raw : rawRow s d z = rawRow s b z := by
    unfold rawRow genesisFlag genesisData loadData createdWord
    simp only [era, e0, gm, k0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide)]
  unfold rowView
  simp only [raw, era, epoch]

theorem Admitted.resume (a : Admitted s d id p) (h : Continues s d t c) :
    Admitted t c id p := by
  have w : sto c t.currentTarget = sto d s.currentTarget := h.storage
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [w]; exact a.gate.admitted
  · rw [w]; exact a.gate.unretired
  · show profileWord (sto c t.currentTarget) id = p
    rw [w]
    exact a.descriptor

/-- With the code its profile names present, an admitted key is active. -/
theorem Admitted.active (a : Admitted s b id p) (codeAt : PresentFor b id p) : Active s b id := by
  refine ⟨a.gate, ?_⟩
  unfold Observed
  rw [show profileWord (sto b s.currentTarget) id = p from a.descriptor]
  exact codeAt

/-- Admission survives a call that keeps the era, the key's status word and its
six profile words. -/
theorem Admitted.keep {keep : Nat → Prop} (a : Admitted s b id p)
    (same : ∀ j, keep j → sto d s.currentTarget j = sto b s.currentTarget j)
    (era : eraWord (sto d s.currentTarget) = eraWord (sto b s.currentTarget))
    (status : keep (mapSlot id 5)) (profile : ∀ i, i < 6 → keep (mapSlot id 4 + i)) :
    Admitted s d id p := by
  have adm := same _ status
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have g := a.gate.admitted
    unfold admittedFlag at g ⊢
    rw [adm, era]
    exact g
  · rw [adm]
    exact a.gate.unretired
  · have prof : profileWord (sto d s.currentTarget) id = profileWord (sto b s.currentTarget) id := by
      unfold profileWord tableAt
      split
      · rfl
      · have p0 := same _ (profile 0 (by decide))
        rw [Nat.add_zero] at p0
        rw [p0, same _ (profile 1 (by decide)), same _ (profile 2 (by decide)),
          same _ (profile 3 (by decide)), same _ (profile 4 (by decide)), same _ (profile 5 (by decide))]
    exact prof.trans a.descriptor

theorem Holds.resume (a : Holds s d z r p) (h : Continues s d t c) :
    Holds t c z r p :=
  ⟨a.width, by rw [rowView_resume h]; exact a.live, a.manage, a.admitted.resume h⟩

/-- A held row is the stored (or genesis) row itself, fresh in the current era
and epoch. -/
theorem Holds.current (a : Holds s b z r p) :
    rawRow s b z = r ∧ r.era % 2^64 = eraWord (words s b) ∧ r.epoch % 2^64 = storedEpoch (words s b) z := by
  have live := a.live
  have bit := a.manage
  unfold rowView at live
  dsimp only at live
  split at live
  · rename_i fresh
    subst live
    exact ⟨rfl, fresh.1, fresh.2⟩
  · rw [← live] at bit
    exact absurd bit (by decide)

/-- With the code of its profile present, the row is a manager. -/
theorem Holds.usable (a : Holds s b z r p) (codeAt : PresentFor b r.id p) : Manager s b (Nat.toB256 z) := by
  have nat : (Nat.toB256 z).toNat = z := by
    rw [toNat_toB256', Nat.mod_eq_of_lt (by have := a.width; omega)]
  unfold Manager
  rw [nat, a.live]
  exact ⟨a.manage, a.admitted.active codeAt⟩

/-- A call that keeps every word the manager check reads and the code of every
account that had code keeps the row and its admission. -/
theorem Holds.keep {keep : Nat → Prop} (a : Holds s b z r p)
    (reads : ManagerReads s b z keep)
    (same : ∀ j, keep j → sto d s.currentTarget j = sto b s.currentTarget j)
    (code : ∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) :
    Holds s d z r p := by
  have row := rowView_frame reads same code
  have era : eraWord (sto d s.currentTarget) = eraWord (sto b s.currentTarget) := by
    unfold eraWord
    rw [same 0 reads.era]
  have status := reads.admission
  have profile := reads.profile
  rw [a.live] at status profile
  exact ⟨a.width, row.trans a.live, a.manage, a.admitted.keep same era status profile⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration
