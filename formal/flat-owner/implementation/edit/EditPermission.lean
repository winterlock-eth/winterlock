import FlatV.EditAllowed
import FlatV.EditRotation
import FlatV.EditIssue
import FlatV.RowLookup
import FlatV.DigestProof

/-! `_allowed(signer, target, issuer.key, next, empty)` (entry 169) as a property of the
rows `rowAt` returns at entry. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

/-- `rowAt(row)` for the row at calldata offset `offset`, read at entry: stale rows read as blank. -/
def lookup (s : Sevm) (b : Devm) (offset : Nat) : RowData :=
  rowView s b (cdw s offset)

theorem lookup_state {a : Devm} (h : a.state = b.state) (offset : Nat) : lookup s a offset = lookup s b offset := by
  unfold lookup
  rw [rowView_state h]

theorem loadData_fields (w : Nat → Nat) (k : Nat) :
    (loadData w k).rights < 256 ∧ (loadData w k).scope < 2^160 ∧ (loadData w k).height < 256 := by
  simp only [loadData]
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem rawRow_fields (s : Sevm) (b : Devm) (z : Nat) :
    (rawRow s b z).rights < 256 ∧ (rawRow s b z).scope < 2^160 ∧ (rawRow s b z).height < 256 := by
  unfold rawRow
  dsimp only
  split
  · split
    · exact ⟨by simp [blank], by simp [blank], by simp [blank]⟩
    · exact ⟨by simp [genesisData], by simp [genesisData], by simp [genesisData]⟩
  · exact loadData_fields _ _

theorem rowView_fields (s : Sevm) (b : Devm) (z : Nat) :
    (rowView s b z).rights < 256 ∧ (rowView s b z).scope < 2^160 ∧ (rowView s b z).height < 256 ∧
      (rowView s b z).stamp < 2^256 := by
  suffices h : (rowView s b z).rights < 256 ∧ (rowView s b z).scope < 2^160 ∧ (rowView s b z).height < 256 from
    ⟨h.1, h.2.1, h.2.2, rowView_stamp_lt s b z⟩
  unfold rowView
  dsimp only
  split
  · exact rawRow_fields s b z
  · exact ⟨by simp [blank], by simp [blank], by simp [blank]⟩

/-- The permission check uses the live issuer and the target's pre-edit stamp.
A zero stamp is the contract's emptiness test. -/
def Allowed (s : Sevm) (b : Devm) : Prop :=
  let issuer := lookup s b 4
  if cdw s 4 = cdw s 36 then
    issuer.rights &&& 2 ≠ 0 ∧ keyWord s 68 160 = issuer.rights ∧ keyWord s 68 64 = issuer.scope
  else
    issuer.rights &&& 1 ≠ 0 ∨
    (cdw s 4 / 2^64 = cdw s 36 / 2^64 ∧ (lookup s b 36).stamp = 0 ∧ keyWord s 68 128 ≠ 0 ∧
      issuer.rights &&& 12 = 12 ∧ (issuer.scope = 0 ∨ keyWord s 68 64 = issuer.scope))

theorem Allowed.state {a : Devm} (h : a.state = b.state) : Allowed s a ↔ Allowed s b := by
  unfold Allowed
  rw [lookup_state h, lookup_state h]

/-- The issuer as `rowAt(signer)` read it at entry is current: the loaded row's era is the owner's
era, its epoch is its group's stored epoch, and the lookup is that row (not the blank row). -/
def CurrentIssuer (s : Sevm) (b : Devm) : Prop :=
  let w := sto b s.currentTarget
  let r := rawRow s b (cdw s 4)
  r.era % 2^64 = eraWord w ∧ r.epoch % 2^64 = storedEpoch w (cdw s 4) ∧ lookup s b 4 = r

/-- All permission paths test a nonzero bit. A stale issuer would read back as the blank row and
could not have passed. -/
theorem Allowed.current (allowed : Allowed s b) : CurrentIssuer s b := by
  have live : lookup s b 4 ≠ blank := by
    intro blanked
    simp only [Allowed, blanked] at allowed
    split_ifs at allowed
    · exact allowed.1 rfl
    rcases allowed with manage | issue
    · exact manage rfl
    exact (by decide : blank.rights &&& 12 ≠ 12) issue.2.2.2.1
  unfold CurrentIssuer
  unfold lookup rowView at live ⊢
  dsimp only at live ⊢
  split_ifs at live ⊢ with fresh
  · exact ⟨fresh.1, fresh.2, rfl⟩
  · exact (live rfl).elim

/-- A returning entry 169 on the issuer key that `rowAt(signer)` placed at `y`, with a flag
that is nonzero only for an empty target. -/
theorem allowedRun {M : Mem} {G base fe x y : Nat} {a : Devm} {empty tag : B256} {S : List B256}
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (at1 : RowAt M base fe x y (lookup s b 4)) (hfe : fe < 2^256)
    (hempty : empty ≠ 0 → (lookup s b 36).stamp = 0)
    (run : SFunc.Run prog s (St a (empty :: Nat.toB256 68 :: Nat.toB256 y ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_230c_c169 (.returned d)) :
    Allowed s b := by
  obtain ⟨hr,ha,_,_⟩ := rowView_fields s b (cdw s 4)
  have qhi := at1.qhi
  unfold Allowed
  split_ifs with eq
  · exact rotation hs ht eq (by omega) hr ha at1.rights at1.scope run
  rcases issue hs ht eq (by omega) hr ha at1.rights at1.scope run with manage | ⟨group,empty,tree,tx,scope⟩
  · exact .inl manage
  exact .inr ⟨group,hempty empty,tree,tx,scope⟩

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.allowedRun
#print axioms Blanc.Lift.FlatSafeOwner.Edit.Allowed.current
