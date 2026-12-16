import FlatV.TagState
import FlatV.EditBridge

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {r : Agile.Row} {v : Scheme}

private theorem sto_mod (u : Devm) (a : Adr) (j : Nat) : sto u a (j % 2^256) = sto u a j := by
  unfold sto
  rw [toB256_mod]

/-- A row `rowAt` reads as live (not blank, not the computed genesis row) stores the current era
and its group's stored epoch in its tag word. -/
theorem stored_tag {z : Nat} (ht : z < 2^128) (live : rowView s d z ≠ FlatSafeOwner.blank)
    (ng : ¬ genesisFlag (sto d s.currentTarget) z (eraWord (sto d s.currentTarget))) :
    sto d s.currentTarget (mapSlot z 3 + 3) % 2^64 = eraWord (sto d s.currentTarget) ∧
      sto d s.currentTarget (mapSlot z 3 + 3) / 2^64 % 2^64 = storedEpoch (sto d s.currentTarget) z := by
  unfold rowView rawRow at live
  dsimp only at live
  rw [ite_eq_right ng, Nat.mod_eq_of_lt ht] at live
  split at live
  · rename_i h
    obtain ⟨e, ep⟩ := h
    simp only [loadData, Nat.mod_mod] at e ep
    exact ⟨e, ep⟩
  · exact (live rfl).elim

private theorem row_tag (hash : c.slot = mapSlot) (x : Devm) (r : Agile.Row) :
    rowEra.read (rowWords c (words s x) r) = sto x s.currentTarget (mapSlot (rowId r) 3 + 3) % 2^64 ∧
      rowEpoch.read (rowWords c (words s x) r) = sto x s.currentTarget (mapSlot (rowId r) 3 + 3) / 2^64 % 2^64 := by
  simp only [rowEra, rowEpoch, Field.read, rowWords, hash, rows, atSlot, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one, Nat.reduceMul, words_mod]
  exact ⟨rfl, rfl⟩

private theorem head_epoch (hash : c.slot = mapSlot) (x : Devm) (g : Nat) :
    headEpoch.read (groupWords c (words s x) g) =
      sto x s.currentTarget (headSlot (eraWord (sto x s.currentTarget)) g + 1) % 2^64 := by
  simp only [headEpoch, Field.read, groupWords, hash, groups, atSlot, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one, Nat.reduceMul, words_mod]
  rw [eraOf_words]
  rfl

/-- After the edit the target row's stored tag is either the current era with the target group's
new epoch (an installation) or era zero (a deletion). -/
private theorem target_tags (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (sep : Separated s b) :
    let a := rowWords c (words s d) (target s)
    rowEra.read a ≤ eraOf (words s d) ∧
      (rowEra.read a = eraOf (words s d) →
        rowEpoch.read a ≤ headEpoch.read (groupWords c (words s d) (target s).group)) := by
  have ht := (edit_bounds image fresh fork sel run).2.1
  have hg : cdw s 36 / 2^64 % 2^64 = cdw s 36 / 2^64 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨te, tp⟩ := row_tag (s := s) hash d (target s)
  dsimp only
  rw [te, tp, head_epoch hash d, rowId_target, eraOf_words]
  by_cases zero : keyWord s 68 0 = 0
  · obtain ⟨o, h⟩ := edit_delete image fresh fork sel zero run
    obtain ⟨c', v', w, _, _, rows, date, root⟩ := h.change
    have e0 := congrArg RowData.era rows.row
    simp only [loadData] at e0
    have ew : sto w s.currentTarget (mapSlot (cdw s 36) 3 + 3) % 2^64 = 0 := by
      by_cases hD : (mapSlot (cdw s 36) 3 + 3) % 2^256 = mapSlot (cdw s 36) 6 % 2^256
      · rw [← sto_mod w, hD, sto_mod w, date.root]
        rfl
      · rw [date.other _ hD]
        exact e0
    have era : sto d s.currentTarget (mapSlot (cdw s 36) 3 + 3) % 2^64 = 0 := by
      by_cases h0 : cdw s 36 = 0 ∧ (mapSlot (cdw s 36) 3 + 3) % 2^256 = 0
      · have s0 := root.slot0
        rw [ite_eq_left h0.1] at s0
        have k0 : sto w s.currentTarget 0 = sto w s.currentTarget (mapSlot (cdw s 36) 3 + 3) := by
          rw [← sto_mod w _ (mapSlot (cdw s 36) 3 + 3), h0.2]
        rw [← sto_mod d, h0.2, s0, k0]
        omega
      · rw [root.frame (fun t0 z => h0 ⟨t0, z⟩)]
        exact ew
    rw [era]
    refine ⟨Nat.zero_le _, fun eq => ?_⟩
    have pos := eraWord_pos (sto d s.currentTarget)
    omega
  have effect := edit_head image fresh fork sel sep run
  have stamp := (edit_live image fresh fork sel zero sep run).2
  have live : rowView s d (cdw s 36) ≠ FlatSafeOwner.blank := by
    intro bl
    apply stamp
    unfold lookup
    rw [bl]
    rfl
  have ng : ¬ genesisFlag (sto d s.currentTarget) (cdw s 36) (eraWord (sto d s.currentTarget)) := by
    rintro ⟨z, _, bit⟩
    have t0 : cdw s 36 = 0 := by rw [Nat.mod_eq_of_lt ht] at z; exact z
    have s0 := effect.slot0
    unfold markedSlot0 at s0
    rw [ite_eq_left t0] at s0
    rw [s0] at bit
    have := sto_lt b s.currentTarget 0
    omega
  obtain ⟨e, ep⟩ := stored_tag ht live ng
  rw [e, ep]
  refine ⟨Nat.le_refl _, fun _ => Nat.le_of_eq ?_⟩
  simp only [storedEpoch, target, hg]

/-- Only the target receives a new tag. Deletion clears it, and siblings keep their epoch bound,
also in the group whose head advanced (the head's epoch is kept). -/
theorem tags (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (sep : Separated s b)
    (frame : Frame s b r v) (pre : Tags c (words s b) r v) :
    Tags c (words s d) r v := by
  have effect := edit_head image fresh fork sel sep run
  have ht := (edit_bounds image fresh fork sel run).2.1
  have gen : eraOf (words s d) = eraOf (words s b) := by
    rw [eraOf_words, eraOf_words, effect.era_eq]
  have admission : statusAdmitted.read (statusWords c (words s d) (Agile.ident v)) =
      statusAdmitted.read (statusWords c (words s b) (Agile.ident v)) := by
    simp only [statusAdmitted, statusWords, Field.read, status, atSlot, Nat.add_zero, words_mod, hash]
    simp only [words]
    rw [effect.frame _ frame.status]
  by_cases same : r = target s
  · subst r
    have tag := target_tags (c := c) image fresh fork sel run hash sep
    exact ⟨tag.1, tag.2, by rw [admission, gen]; exact pre.admission⟩
  obtain ⟨de, dp⟩ := row_tag (s := s) hash d r
  obtain ⟨be, bp⟩ := row_tag (s := s) hash b r
  have keep : sto d s.currentTarget (mapSlot (rowId r) 3 + 3) = sto b s.currentTarget (mapSlot (rowId r) 3 + 3) :=
    effect.frame _ (frame.row same 3 (by decide))
  have epoch : headEpoch.read (groupWords c (words s d) r.group) =
      headEpoch.read (groupWords c (words s b) r.group) := by
    rw [head_epoch hash d, head_epoch hash b, effect.era_eq]
    by_cases grp : r.group = (target s).group
    · obtain ⟨o, alike, _, ep, _⟩ := effect.head
      have hw : headSlot (eraWord (sto b s.currentTarget)) r.group = headWord s b := by
        simp only [headWord, installHead, grp, target]
        rw [Nat.mod_eq_of_lt (by omega : cdw s 36 / 2^64 < 2^64)]
      rw [hw, ep]
      simp only [oldEpoch, headOf, headWords_epoch, alike.sto, headWord, installHead]
    · rw [effect.frame _ (frame.rest grp 1 (by decide))]
  have row : rowEra.read (rowWords c (words s d) r) = rowEra.read (rowWords c (words s b) r) := by
    rw [de, be, keep]
  have tag : rowEpoch.read (rowWords c (words s d) r) = rowEpoch.read (rowWords c (words s b) r) := by
    rw [dp, bp, keep]
  refine ⟨?_, fun eq => ?_, by rw [admission, gen]; exact pre.admission⟩
  · rw [row, gen]
    exact pre.row
  · rw [row, gen] at eq
    rw [tag, epoch]
    exact pre.epoch eq

end Blanc.Lift.FlatSafeOwner.Edit
