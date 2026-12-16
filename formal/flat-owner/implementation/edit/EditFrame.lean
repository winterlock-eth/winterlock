import FlatV.EditStamp

/-! Storage observations across one edit. Only the edited row, its group head, its dated slot and
(for row 0) `_rootWritten` change. Another row reads the same, a sibling sees the same epoch, and
the edited group's head is the history codec's head of the group after the write. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {k : Credential} {g : Local.Group}

/-- The words one representation query reads that an edit could write must be apart from what
it writes: another row's five words, another group's two head words, the profile's status word
and its one-time flag. -/
structure Frame (s : Sevm) (b : Devm) (r : Agile.Row) (v : Scheme) : Prop where
  row : r ≠ target s → ∀ i, i < 5 → Untouched s b (mapSlot (rowId r) 3 + i)
  rest : r.group ≠ (target s).group → ∀ i, i < 2 →
    Untouched s b (headSlot (eraWord (sto b s.currentTarget)) r.group + i)
  status : Untouched s b (mapSlot (Agile.ident v) 5)
  profileFlag : Untouched s b (mapSlot (Agile.ident v) 4 + 5)

section congr
variable {w w' : Flat.Storage.Words}

/-- A field of a word list depends only on its word. -/
theorem read_congr {f : Flat.Storage.Field} (same : w f.slot = w' f.slot) : f.read w = f.read w' := by
  unfold Field.read
  rw [same]

theorem headAt_congr {gr : Nat} (hera : eraOf w = eraOf w') (made : created.read w = created.read w')
    (h0 : groupWords c w gr 0 = groupWords c w' gr 0) (h1 : groupWords c w gr 1 = groupWords c w' gr 1) :
    headAt c w gr = headAt c w' gr := by
  have e0 : headDigest.read (groupWords c w gr) = headDigest.read (groupWords c w' gr) := read_congr h0
  have e1 : headEpoch.read (groupWords c w gr) = headEpoch.read (groupWords c w' gr) := read_congr h1
  have e2 : headWrites.read (groupWords c w gr) = headWrites.read (groupWords c w' gr) := read_congr h1
  unfold headAt
  dsimp only
  rw [e0, e1, e2, hera, made]

theorem live_congr (hera : eraOf w = eraOf w') (gen : genesisRow w r ↔ genesisRow w' r)
    (made : created.read w = created.read w')
    (row : ∀ i, i < 5 → rowWords c w r i = rowWords c w' r i)
    (epoch : headEpoch.read (groupWords c w r.group) = headEpoch.read (groupWords c w' r.group)) :
    live c w r = live c w' r := by
  have fr (f : Flat.Storage.Field) (hf : f.slot < 5) : f.read (rowWords c w r) = f.read (rowWords c w' r) :=
    read_congr (row f.slot hf)
  have cred : credential c.chain (rowWords c w r) = credential c.chain (rowWords c w' r) := by
    unfold credential profileId
    rw [fr Flat.Storage.rights (by decide), fr Flat.Storage.scope (by decide), fr Flat.Storage.height (by decide),
      fr builtin (by decide), fr storedProfile (by decide), fr Flat.Storage.material (by decide),
      fr Flat.Storage.start (by decide)]
  have tag : rowTag c w r = rowTag c w' r := by
    unfold rowTag
    by_cases hg : genesisRow w r
    · rw [ite_eq_left hg, ite_eq_left (gen.mp hg), made]
    · rw [ite_eq_right hg, ite_eq_right (fun h => hg (gen.mpr h)), fr rowEra (by decide),
        fr Flat.Storage.rowEpoch (by decide)]
  unfold live
  dsimp only
  rw [tag, hera, epoch, cred, fr rowStamp (by decide)]
  by_cases hg : genesisRow w r
  · rw [ite_eq_left hg, ite_eq_left (gen.mp hg)]
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg (gen.mpr h))]

theorem phase_congr {id : Nat} (hera : eraOf w = eraOf w')
    (word : statusWords c w id 0 = statusWords c w' id 0) : phase c w id = phase c w' id := by
  have ra : statusRetired.read (statusWords c w id) = statusRetired.read (statusWords c w' id) := read_congr word
  have ad : statusAdmitted.read (statusWords c w id) = statusAdmitted.read (statusWords c w' id) := read_congr word
  unfold phase
  dsimp only
  rw [ra, ad, hera]

theorem oneTime_congr {id : Nat}
    (word : atSlot w (c.slot id profiles.slot) 5 = atSlot w' (c.slot id profiles.slot) 5) :
    (profileOf c w id).oneTime = (profileOf c w' id).oneTime := by
  have eq : Flat.Storage.oneTime.read (atSlot w (c.slot id profiles.slot)) =
      Flat.Storage.oneTime.read (atSlot w' (c.slot id profiles.slot)) := read_congr word
  unfold profileOf
  split
  · rfl
  · unfold tableProfile
    dsimp only
    rw [eq]

end congr

theorem nextCodec_live (x : Option Credential) (w : Flat.Storage.Words) (r : Agile.Row) :
    live (nextCodec s c m k g x) w r = live c w r := rfl

private theorem group_word (hash : c.slot = mapSlot) (x : Devm) (gr i : Nat) :
    groupWords c (words s x) gr i = sto x s.currentTarget (headSlot (eraWord (sto x s.currentTarget)) gr + i) := by
  simp only [groupWords, hash, groups, eraOf_words, headSlot]
  exact atOffset s x _ i

private theorem row_word (hash : c.slot = mapSlot) (x : Devm) (r : Agile.Row) (i : Nat) :
    rowWords c (words s x) r i = sto x s.currentTarget (mapSlot (rowId r) 3 + i) := by
  simp only [rowWords, hash, rows]
  exact atOffset s x _ i

private theorem low_fields (effect : HeadEffect s b d) :
    eraOf (words s d) = eraOf (words s b) ∧ created.read (words s d) = created.read (words s b) ∧
      era.read (words s d) = era.read (words s b) := by
  have low := effect.low_eq
  refine ⟨by rw [eraOf_words, eraOf_words, effect.era_eq], ?_, ?_⟩
  · simp only [created, Field.read, words, Nat.reduceMul, Nat.reducePow] at low ⊢
    omega
  · simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul,
      Nat.reducePow] at low ⊢
    omega

/-- The target group's head after the write: the digest `_install` (or the removal) stored, the
same epoch, one more write. -/
theorem target_group (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (ht : cdw s 36 < 2^128)
    (effect : HeadEffect s b d) :
    headAt c (words s d) (target s).group =
      ⟨writeHash s b, (headOf s b (cdw s 36)).epoch, (headOf s b (cdw s 36)).writes + 1⟩ ∧
    headEpoch.read (groupWords c (words s d) (target s).group) = (headOf s b (cdw s 36)).epoch := by
  obtain ⟨o, al, dig, ep, cnt⟩ := effect.head
  have own := genesis_code genesis
  have ho := Alike.headOf_eq al own (cdw s 36)
  have tg : (target s).group = cdw s 36 / 2^64 % 2^64 := by
    simp only [target]
    omega
  have slot : headSlot (eraWord (sto d s.currentTarget)) (target s).group = headWord s b := by
    rw [effect.era_eq, tg]
    rfl
  have w0 := group_word (s := s) hash d (target s).group 0
  have w1 := group_word (s := s) hash d (target s).group 1
  rw [Nat.add_zero, slot] at w0
  rw [slot] at w1
  unfold writeHash at dig
  unfold oldEpoch at ep
  unfold newCount at cnt
  rw [ho] at dig ep cnt
  have epoch : headEpoch.read (groupWords c (words s d) (target s).group) = (headOf s b (cdw s 36)).epoch := by
    simp only [headEpoch, Field.read, w1, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
    exact ep
  have writes : headWrites.read (groupWords c (words s d) (target s).group) = (headOf s b (cdw s 36)).writes + 1 := by
    simp only [headWrites, Field.read, w1, Nat.reduceMul]
    exact cnt
  have pos : headWrites.read (groupWords c (words s d) (target s).group) ≠ 0 := by
    rw [writes]
    omega
  refine ⟨?_, epoch⟩
  unfold headAt
  dsimp only
  rw [ite_eq_right (fun h => pos h.2.2.1)]
  have digest : headDigest.read (groupWords c (words s d) (target s).group) =
      installHash (cdw s 36) (keyWord s 68) (headOf s b (cdw s 36)) := by
    simp only [headDigest, Field.read, w0, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
    rw [Nat.mod_eq_of_lt (sto_lt ..)]
    exact dig
  rw [epoch, writes, digest]
  rfl

/-- The representation of row `r` survives the edit under the next codec, given the target row
after the call (`edit_target`) and the edit's key bytes. -/
theorem preserve_edit (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = historyHead)
    (ht : cdw s 36 < 2^128) (effect : HeadEffect s b d)
    (bytes : keyBytes (replacement s d) = editKeyBytes s)
    (written : live c (words s d) (target s) = (replacement s d).map
      (fun x => (x, nextStamp s c m k g (replacement s d) (updated s d m g).ledger (target s) (newPrefix s d m))))
    (pre : RepAt c (words s b) m r v) (frame : Frame s b r v) :
    RepAt (nextCodec s c m k g (replacement s d)) (words s d) (updated s d m g) r v := by
  obtain ⟨hera, made, rawEra⟩ := low_fields effect
  obtain ⟨tgView, tgEpoch⟩ := target_group hash genesis ht effect
  have hv := headOf_view hash genesis.key head (cdw s 36)
  have tg : cdw s 36 / 2^64 % 2^64 = (target s).group := by
    simp only [target]
    omega
  rw [tg] at hv
  -- the group facts
  have groupFacts : headEpoch.read (groupWords c (words s d) r.group) =
        ((updated s d m g).ledger.current.base.book r.group).epoch ∧
      (headAt c (words s d) r.group).writes = ((updated s d m g).ledger.current.base.book r.group).writes.length ∧
      (headAt c (words s d) r.group).digest = c.head r.group ((updated s d m g).ledger.current.base.book r.group) ∧
      headEpoch.read (groupWords c (words s d) r.group) = headEpoch.read (groupWords c (words s b) r.group) := by
    by_cases same : r.group = (target s).group
    · have ep := pre.groupEpoch
      have wr := pre.writes
      have dg := pre.digest
      rw [same] at ep wr dg ⊢
      rw [updated_group, tgView, tgEpoch]
      have he : (headOf s b (cdw s 36)).epoch = headEpoch.read (groupWords c (words s b) (target s).group) := by
        rw [hv, headAt_epoch]
      refine ⟨?_, ?_, ?_, he⟩
      · rw [he, ep]
        rfl
      · show (headOf s b (cdw s 36)).writes + 1 = (newPrefix s d m).writes.length
        rw [hv, wr]
        simp only [newPrefix, Local.Group.put, List.length_cons]
      · show writeHash s b = c.head (target s).group (newPrefix s d m)
        have fb : keyBytes (replacement s d) = fieldBytes (keyWord s 68) := bytes
        rw [head, newPrefix]
        simp only [historyHead, Local.Group.put]
        rw [historyDigest_install fb, show rowId ⟨(target s).group, (target s).id⟩ = cdw s 36 from rowId_target s]
        unfold writeHash
        rw [hv, dg, wr, headAt_epoch, ep, head]
        rfl
    · rw [updated_book_other same]
      have g0 := group_word (s := s) hash d r.group 0
      have g1 := group_word (s := s) hash d r.group 1
      have b0 := group_word (s := s) hash b r.group 0
      have b1 := group_word (s := s) hash b r.group 1
      rw [effect.era_eq, effect.frame _ (frame.rest same 0 (by decide)), ← b0] at g0
      rw [effect.era_eq, effect.frame _ (frame.rest same 1 (by decide)), ← b1] at g1
      have ha := headAt_congr hera made g0 g1
      have he : headEpoch.read (groupWords c (words s d) r.group) = headEpoch.read (groupWords c (words s b) r.group) := by
        simp only [headEpoch, Field.read, g1]
      rw [ha, he]
      exact ⟨pre.groupEpoch, pre.writes, pre.digest, rfl⟩
  obtain ⟨gEpoch, gWrites, gDigest, gSame⟩ := groupFacts
  refine ⟨?_, ?_, gEpoch, gWrites, gDigest, ?_, ?_, ?_⟩
  · rw [hera]
    exact pre.generation
  · show planOf c (words s d) = c.plan m.ledger.current.base.era
    rw [← pre.plan]
    unfold planOf
    rw [rawEra]
    simp only [Flat.Storage.planHash, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul,
      effect.plan]
  · rw [nextCodec_live]
    by_cases same : r = target s
    · subst same
      rw [written, updated_target, Option.map_map]
      rfl
    rw [updated_other same]
    have frozen : live c (words s d) r = live c (words s b) r := by
      have gen : genesisRow (words s d) r ↔ genesisRow (words s b) r := by
        by_cases zero : cdw s 36 = 0
        · have notRoot : ¬ (r.group = 0 ∧ r.id = 0) := by
            rintro ⟨h1, h2⟩
            apply same
            show (⟨r.group, r.id⟩ : Agile.Row) = ⟨cdw s 36 / 2^64, cdw s 36 % 2^64⟩
            rw [h1, h2, zero, Nat.zero_div, Nat.zero_mod]
          unfold genesisRow
          exact ⟨fun h => (notRoot ⟨h.1, h.2.1⟩).elim, fun h => (notRoot ⟨h.1, h.2.1⟩).elim⟩
        · have s0 : words s d 0 = words s b 0 := by
            show sto d s.currentTarget 0 = sto b s.currentTarget 0
            rw [effect.slot0]
            unfold markedSlot0
            rw [ite_eq_right zero]
          unfold genesisRow
          simp only [hera, rootWritten, Field.read, s0]
      refine live_congr hera gen made (fun i hi => ?_) gSame
      rw [row_word hash d, row_word hash b]
      exact effect.frame _ (frame.row same i hi)
    rw [frozen, pre.credential]
    congr 1
    funext p
    rcases p with ⟨k', h'⟩
    simp only [nextCodec, stamp_stable same]
  · show phase c (words s d) (Agile.ident v) = m.catalog v
    rw [← pre.catalog]
    refine phase_congr hera ?_
    simp only [statusWords, hash, status]
    rw [atOffset s d, atOffset s b, Nat.add_zero]
    exact effect.frame _ frame.status
  · intro enabled
    show (profileOf c (words s d) (Agile.ident v)).oneTime = Agile.kind v
    rw [← pre.kindOf enabled]
    refine oneTime_congr ?_
    simp only [hash, profiles]
    rw [atOffset s d, atOffset s b]
    exact effect.frame _ frame.profileFlag

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.preserve_edit
