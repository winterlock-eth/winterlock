import FlatV.MigrationRotate

/-! `SurvivorAfter` for a survivor other than the target row: an existing manager whose words
`_manager` reads lie apart from the words the edit writes stays a manager after either branch,
the installing one and the deleting one. Self-rotation is `Rotation.prepare`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {z : Nat} {r : RowData} {p : Profile}

/-- What `_manager(z)` reads, apart from the words an edit of row `cdw s 36` writes
(`Edit.Untouched`): the row's five words, its key's status word and six profile words, and its
group's epoch word unless the group is the target's (the edit keeps that group's epoch and
counts one more write). Also the member's own code and, for a built-in profile, the pinned
verifier's code. Slot 0 needs no premise: the edit keeps the era, and the `_rootWritten` bit it
sets for a target row 0 is read only for row 0, which the row words' separation then rules out.
The row words' separation also rules out the target row itself. -/
structure SurvivorReads (s : Sevm) (b : Devm) (z : Nat) : Prop where
  row : ∀ i, i < 5 → Edit.Untouched s b (mapSlot (z % 2^128) 3 + i)
  head : z / 2^64 % 2^64 = cdw s 36 / 2^64 % 2^64 ∨
    Edit.Untouched s b (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1)
  admission : Edit.Untouched s b (mapSlot (rowView s b z).id 5)
  profile : ∀ i, i < 6 → Edit.Untouched s b (mapSlot (rowView s b z).id 4 + i)
  self : (selfCode s b).toList ≠ []
  pinned : builtinCode (rowView s b z).id ≠ 0 →
    (b.getCode (Nat.toB256 (builtinProfile (builtinCode (rowView s b z).id)).dependency).toAdr).toList ≠ []

/-- A manager row whose reads lie apart from an edit's writes is a manager after the edit:
the edit's head effect keeps the era, every untouched word and, in the target's group, the
epoch, and every account that had code keeps it. -/
theorem manager_after (eff : Edit.HeadEffect s b d)
    (code : ∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x)
    (hz : z < 2^256) (mgr : Manager s b (Nat.toB256 z)) (reads : SurvivorReads s b z) :
    Manager s d (Nat.toB256 z) := by
  have nat : (Nat.toB256 z).toNat = z := by rw [toNat_toB256', Nat.mod_eq_of_lt hz]
  unfold Manager at mgr ⊢
  rw [nat] at mgr ⊢
  have same : ∀ j, Edit.Untouched s b j → sto d s.currentTarget j = sto b s.currentTarget j := eff.frame
  have gm : genesisMaterial s d = genesisMaterial s b := by
    unfold genesisMaterial selfCode
    rw [code _ reads.self]
  have era : eraWord (sto d s.currentTarget) = eraWord (sto b s.currentTarget) := eff.era_eq
  have hk (i : Nat) (h : i < 5) := same _ (reads.row i h)
  have k0 := hk 0 (by decide)
  rw [Nat.add_zero] at k0
  -- slot 0 is kept when the target is not row 0, and the survivor is row 0 only then
  have s0 : z % 2^128 = 0 → sto d s.currentTarget 0 = sto b s.currentTarget 0 := by
    intro z0
    have t0 : cdw s 36 ≠ 0 := by
      intro t0
      have apart := (reads.row 0 (by decide)).2.2.1 (mapSlot (cdw s 36) 3) (by simp [Edit.rowWrites])
      rw [z0, t0, Nat.add_zero] at apart
      exact apart rfl
    rw [eff.slot0]
    unfold Edit.markedSlot0
    rw [ite_eq_right t0]
  have epoch : storedEpoch (sto d s.currentTarget) z = storedEpoch (sto b s.currentTarget) z := by
    unfold storedEpoch
    rw [era]
    rcases reads.head with g | apart
    · have hw : headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) = Edit.headWord s b := by
        unfold Edit.headWord Edit.installHead
        rw [g]
      obtain ⟨o, al, _, ep, _⟩ := eff.head
      rw [hw, ep]
      unfold Edit.oldEpoch Edit.headOf
      dsimp only
      rw [headWords_epoch, show sto o s.currentTarget = sto b s.currentTarget from al.sto]
      rfl
    · rw [same _ apart]
  have raw : rawRow s d z = rawRow s b z := by
    by_cases z0 : z % 2^128 = 0
    · have e0 := s0 z0
      unfold rawRow genesisFlag genesisData loadData createdWord
      simp only [era, e0, gm, k0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide)]
    · have nf : ∀ (w : Nat → Nat) (e : Nat), ¬ genesisFlag w z e := fun _ _ h => z0 h.1
      unfold rawRow
      dsimp only
      rw [ite_eq_right (nf _ _), ite_eq_right (nf _ _)]
      unfold loadData
      simp only [k0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide)]
  have row : rowView s d z = rowView s b z := by
    unfold rowView
    simp only [raw, era, epoch]
  rw [row]
  obtain ⟨bit, gate, obs⟩ := mgr
  have adm := same _ reads.admission
  refine ⟨bit, ⟨?_, ?_⟩, ?_⟩
  · have g := gate.admitted
    unfold admittedFlag at g ⊢
    rw [adm, era]
    exact g
  · rw [adm]
    exact gate.unretired
  · have prof : profileWord (sto d s.currentTarget) (rowView s b z).id =
        profileWord (sto b s.currentTarget) (rowView s b z).id := by
      unfold profileWord tableAt
      split
      · rfl
      · have p0 := same _ (reads.profile 0 (by decide))
        rw [Nat.add_zero] at p0
        rw [p0, same _ (reads.profile 1 (by decide)), same _ (reads.profile 2 (by decide)),
          same _ (reads.profile 3 (by decide)), same _ (reads.profile 4 (by decide)),
          same _ (reads.profile 5 (by decide))]
    unfold Observed at obs ⊢
    rw [prof]
    refine Catalog.PresentFor.kept obs ?_ code
    intro bc
    have q : profileWord (sto b s.currentTarget) (rowView s b z).id =
        builtinProfile (builtinCode (rowView s b z).id) := by
      unfold profileWord
      rw [ite_eq_left bc]
    rw [q]
    exact reads.pinned bc

/-- `SurvivorAfter` for a survivor other than the target: a manager at entry whose reads lie
apart from the edit's writes (`SurvivorReads`), under the edit's slot separation. Both branches:
the installing one through `_install`'s effect, the deleting one through `_store`'s blank row,
the cleared dated slot and `_rootWritten`. -/
theorem SurvivorAfter.other (sep : Edit.Separated s b) (mgr : Edit.Survivor s b)
    (reads : SurvivorReads s b (cdw s 324)) : Update.SurvivorAfter s b := by
  intro o d al branch
  have d0 : mapSlot (cdw s 36) 6 % 2^256 ≠ 0 := (sep.low (mapSlot (cdw s 36) 6) (by simp [Edit.rowWrites])).1
  have eff : Edit.HeadEffect s b d ∧ (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) := by
    by_cases del : cdw s 68 = 0
    · rw [ite_eq_left del] at branch
      obtain ⟨⟨c, v, w, adv, rows, date, root⟩, kept⟩ := branch
      refine ⟨Edit.migrationEffect al sep adv rows.other (fun j z t => (root.frame z).trans (date.other j t)) ?_,
        fun x hx => (kept x).trans (al.code x hx)⟩
      rw [root.slot0, date.other 0 (fun e => d0 e.symm)]
      rfl
    · rw [ite_eq_right del] at branch
      obtain ⟨c, v, w, hu, _, _, rows, root, date, _, ucode, _⟩ := branch
      refine ⟨Edit.migrationEffect al sep hu rows.other (fun j z t => (date.other j t).trans (root.frame z)) ?_,
        fun x hx => (ucode x).trans (al.code x hx)⟩
      rw [date.other 0 (fun e => d0 e.symm), root.slot0]
      rfl
  exact manager_after eff.1 eff.2 (cdw_lt s 324) mgr reads

/-- The same from the migration's manager facts: row `z`, named by the survivor hint, holds
the row `r` with the manage right and an admitted key whose profile's code is present. -/
theorem SurvivorAfter.held (hint : cdw s 324 = z) (held : Holds s b z r p) (codeAt : PresentFor b r.id p)
    (sep : Edit.Separated s b) (reads : SurvivorReads s b z) : Update.SurvivorAfter s b := by
  subst hint
  exact SurvivorAfter.other sep (held.usable codeAt) reads

end Blanc.Lift.FlatSafeOwner.Live.Migration
