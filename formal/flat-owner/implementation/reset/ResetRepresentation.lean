import FlatV.ResetSigner
import FlatV.EditHistory

/-! Reset starts a fresh book in a higher era. Only the successor's row carries the new
era; other rows keep their old bytes and read as absent, and the successor's profile is
admitted in the new era while every retirement flag stays. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme} {m : Agile.State}

/-- The new ledger has one registration, whose stamp binds the issuer, the context and both
facts. The plan codec hashes the four plan words (`_planHash`); it agrees with
`genesisPlanOf` on the genesis plan. -/
def nextCodec (s : Sevm) (b : Devm) (c : Codec) : Codec :=
  { c with
    plan := fun p => Hk (be 32 p.height ++ be 32 (rowId ⟨p.group,p.id⟩) ++
      be 32 p.verifier ++ be 32 p.pk)
    stamp := fun _ _ _ => newStamp s b }

theorem nextCodec_plan (s : Sevm) (b : Devm) (c : Codec) :
    (nextCodec s b c).plan (plan s) = Reset.planHash s := by
  simp only [nextCodec, plan, Reset.planHash]
  rw [show rowId ⟨(heir s).group,(heir s).id⟩ = cdw s 68 from rowId_heir s]

/-- The codec's heads of the book after the reset: the successor group's single write is
the head `_install` computes on an empty head, and an empty group's head is zero. Both hold
for a history codec that starts from zero and chains `installHash` over the writes. -/
structure HeadCodec (s : Sevm) (c : Codec) : Prop where
  first : c.head (heir s).group (newGroup s) = firstHash s
  empty : ∀ g, c.head g ⟨0,[]⟩ = 0

/-- The successor's root key has the bytes of `_root(next)`. -/
theorem root_bytes (s : Sevm) : Edit.keyBytes (some (managerKey s)) = Edit.fieldBytes (rootFields s) := by
  simp only [Edit.keyBytes, managerKey, firstKey, scheme, Agile.ident, keyMaterial, Edit.scopeWord,
    Edit.keyStart, Edit.keyHeight, Edit.encodeMask, Edit.fieldBytes, rootFields]
  rfl

/-- The history codec's head of the successor's group is the head `_install` computes. -/
theorem first_head (s : Sevm) : Edit.historyHead (heir s).group (newGroup s) = firstHash s := by
  have id : rowId ⟨(heir s).group,(heir s).id⟩ = cdw s 68 := rowId_heir s
  rw [newGroup, Edit.historyHead_single (root_bytes s), id]
  rfl

/-- The history codec (edit's `c.head = historyHead`) has the genesis head. -/
theorem genesisHead_of_history (head : c.head = Edit.historyHead) : GenesisHead c := by
  unfold GenesisHead
  rw [head]
  exact Edit.historyHead_genesis c.genesis

/-- The history codec has the heads of the book after a reset. -/
theorem heads_of_history (s : Sevm) (head : c.head = Edit.historyHead) : HeadCodec s c :=
  ⟨by rw [head]; exact first_head s, fun g => by rw [head]; exact Edit.historyHead_empty g 0⟩

/-- What a lookup of row `r` and scheme `v` needs from the pre-state: the words reset writes
are apart from the words the lookup reads, an old row tag is at most the old era, the new
era's heads of other groups are blank, and admission tags are at most the old era. -/
structure Frame (s : Sevm) (b : Devm) (c : Codec) (r : Agile.Row) (v : Scheme) : Prop where
  named : Agile.ident v = cdw s 100 → v = .reusable (cdw s 100)
  row : r ≠ heir s → Untouched s (mapSlot (rowId r) 3 + 3)
  old : r ≠ heir s → rowEra.read (rowWords c (words s b) r) ≤ eraOf (words s b)
  rest : r.group ≠ (heir s).group → ∀ i, i < 2 → Untouched s (headSlot (cdw s 36) r.group + i)
  blank : r.group ≠ (heir s).group → ∀ i, i < 2 → words s b (headSlot (cdw s 36) r.group + i) = 0
  admission : Agile.ident v ≠ cdw s 100 → Untouched s (mapSlot (Agile.ident v) 5)
  bounded : statusAdmitted.read (statusWords c (words s b) (Agile.ident v)) ≤ eraOf (words s b)
  profile : Agile.ident v = cdw s 100 → Untouched s (mapSlot (cdw s 100) 4 + 5)

theorem next_book (s : Sevm) (m : Agile.State) (group : Nat) :
    (next s m).ledger.current.base.book group =
      if group = (heir s).group then newGroup s else ⟨0,[]⟩ := rfl

theorem next_row (s : Sevm) (m : Agile.State) (r : Agile.Row) :
    Agile.row (next s m) r = if r = heir s then some (managerKey s,newGroup s) else none := by
  rw [Agile.row,next_book]
  by_cases same : r = heir s
  · subst r
    simp only [↓reduceIte,newGroup,Local.Group.get,Local.lookup,Option.map_some]
  by_cases group : r.group = (heir s).group
  · have ne : r.id ≠ (heir s).id := fun h => same (congrArg₂ Agile.Row.mk group h)
    simp only [group,↓reduceIte,newGroup,Local.Group.get,Local.lookup,
      ite_eq_right ne,ite_eq_right same]
  simp only [ite_eq_right group,ite_eq_right same,Local.Group.get,Local.lookup]

theorem era_after (auth : Authorized s b) (effect : Effect s b d) :
    era.read (words s d) = cdw s 36 ∧ eraOf (words s d) = cdw s 36 ∧ eraOf (words s b) < cdw s 36 := by
  have step := auth.guarded.step
  have pos := eraWord_pos (sto b s.currentTarget)
  have e : era.read (words s d) = cdw s 36 := by
    simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
    exact effect.era
  refine ⟨e,?_,?_⟩
  · rw [eraOf, e, ite_eq_right (by unfold Flat.Reconcile.Bounded.Step at step; omega)]
  · rw [eraOf_words]
    exact step.1

theorem heir_group (auth : Authorized s b) : (heir s).group = cdw s 68 / 2^64 % 2^64 := by
  have := auth.row
  simp only [heir]
  omega

private theorem head_words (hash : c.slot = mapSlot) (auth : Authorized s b) (effect : Effect s b d)
    (g i : Nat) :
    groupWords c (words s d) g i = sto d s.currentTarget (headSlot (cdw s 36) g + i) := by
  simp only [groupWords, groups, hash, (era_after auth effect).2.1]
  exact atOffset s d _ i

private theorem group_view (hash : c.slot = mapSlot) (auth : Authorized s b) (effect : Effect s b d)
    (heads : HeadCodec s c) (frame : Frame s b c r v) :
    headEpoch.read (groupWords c (words s d) r.group) = ((next s m).ledger.current.base.book r.group).epoch ∧
      (headAt c (words s d) r.group).writes =
        ((next s m).ledger.current.base.book r.group).writes.length ∧
      (headAt c (words s d) r.group).digest = c.head r.group ((next s m).ledger.current.base.book r.group) := by
  have ea := era_after auth effect
  have two : cdw s 36 ≠ 1 := by
    have := eraWord_pos (sto b s.currentTarget)
    have lt := ea.2.2
    rw [eraOf_words] at lt
    omega
  have stored : headAt c (words s d) r.group = ⟨headDigest.read (groupWords c (words s d) r.group),
      headEpoch.read (groupWords c (words s d) r.group), headWrites.read (groupWords c (words s d) r.group)⟩ := by
    unfold headAt
    rw [ite_eq_right (fun h => two (ea.2.1 ▸ h.1))]
  have smod (i : Nat) : sto d s.currentTarget i % 2^256 = sto d s.currentTarget i := Nat.mod_eq_of_lt (sto_lt ..)
  have w0 := head_words hash auth effect r.group 0
  have w1 := head_words hash auth effect r.group 1
  rw [Nat.add_zero] at w0
  rw [stored, next_book]
  simp only [headDigest, headEpoch, headWrites, Field.read, w0, w1, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.reduceMul, smod]
  by_cases same : r.group = (heir s).group
  · rw [ite_eq_left same, same]
    refine ⟨?_, ?_, ?_⟩
    · rw [heir_group auth]
      exact effect.epoch
    · rw [heir_group auth]
      exact effect.count
    · rw [heads.first, heir_group auth]
      exact effect.digest
  · rw [ite_eq_right same]
    have blank (i : Nat) (hi : i < 2) : sto d s.currentTarget (headSlot (cdw s 36) r.group + i) = 0 :=
      (effect.other _ (frame.rest same i hi)).trans (frame.blank same i hi)
    have z0 := blank 0 (by decide)
    have z1 := blank 1 (by decide)
    rw [Nat.add_zero] at z0
    rw [z0, z1, heads.empty]
    exact ⟨rfl, rfl, rfl⟩

theorem heir_live (hash : c.slot = mapSlot) (auth : Authorized s b) (effect : Effect s b d) :
    live c (words s d) (heir s) = some (managerKey s,newStamp s b) := by
  have ea := era_after auth effect
  have two : cdw s 36 ≠ 1 := by
    have := eraWord_pos (sto b s.currentTarget)
    have lt := ea.2.2
    rw [eraOf_words] at lt
    omega
  have gr : ¬ genesisRow (words s d) (heir s) := fun h => two (ea.2.1 ▸ h.2.2.1)
  rw [live_stored _ _ _ gr]
  have hrow (i : Nat) : rowWords c (words s d) (heir s) i = sto d s.currentTarget (mapSlot (cdw s 68) 3 + i) := by
    simp only [rowWords, hash, rowId_heir, rows]
    exact atOffset s d _ i
  have smod (i : Nat) : sto d s.currentTarget i % 2^256 = sto d s.currentTarget i := Nat.mod_eq_of_lt (sto_lt ..)
  have g1 := head_words hash auth effect (heir s).group 1
  rw [heir_group auth] at g1
  have data := effect.key
  unfold loadData at data
  simp only [RowData.mk.injEq] at data
  obtain ⟨hId,hMat,hScope,_,hHeight,hRights,hStamp,hEra,hEpoch⟩ := data
  have t : rowEra.read (rowWords c (words s d) (heir s)) = eraOf (words s d) ∧
      rowEpoch.read (rowWords c (words s d) (heir s)) = headEpoch.read (groupWords c (words s d) (heir s).group) := by
    simp only [rowEra, Flat.Storage.rowEpoch, headEpoch, Field.read, hrow, ea.2.1, Nat.mul_zero, Nat.pow_zero,
      Nat.div_one, Nat.reduceMul]
    rw [heir_group auth, g1]
    exact ⟨hEra, by rw [hEpoch, effect.epoch]⟩
  rw [ite_eq_left t]
  have cred : credential c.chain (rowWords c (words s d) (heir s)) = managerKey s := by
    simp only [credential, Flat.Storage.rights, Flat.Storage.scope, Flat.Storage.height, profileId, builtin,
      storedProfile, Flat.Storage.material, Flat.Storage.start, Field.read, hrow, Nat.add_zero, Nat.mul_zero,
      Nat.pow_zero, Nat.div_one, Nat.reduceMul, smod]
    simp only [Nat.reducePow] at hId hMat hScope hHeight hRights ⊢
    rw [hRights, hScope, hHeight, hMat, hId]
    simp only [managerKey, firstKey, ↓reduceIte]
    have b0 : Nat.testBit 3 0 = true := by decide
    have b1 : Nat.testBit 3 1 = true := by decide
    have b2 : Nat.testBit 3 2 = false := by decide
    have b3 : Nat.testBit 3 3 = false := by decide
    have b4 : Nat.testBit 3 4 = false := by decide
    have b5 : Nat.testBit 3 5 = false := by decide
    rw [b0, b1, b2, b3, b4, b5]
  have st : rowStamp.read (rowWords c (words s d) (heir s)) = newStamp s b := by
    simp only [rowStamp, Field.read, hrow, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, smod]
    exact hStamp
  rw [cred, st]

private theorem next_live (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (frame : Frame s b c r v) :
    live c (words s d) r = (Agile.row (next s m) r).map (fun (k,_) => (k,newStamp s b)) := by
  rw [next_row]
  by_cases same : r = heir s
  · subst r
    rw [ite_eq_left rfl]
    exact heir_live hash auth effect
  rw [ite_eq_right same,Option.map_none]
  have ea := era_after auth effect
  refine reset_invalidates c (words s b) (words s d) r (frame.old same) ?_ (by rw [ea.2.1]; exact ea.2.2)
  simp only [rowWords,hash,rows]
  rw [atOffset s d, atOffset s b]
  exact effect.other _ (frame.row same)

private theorem next_catalog (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (pre : RepAt c (words s b) m r v) (frame : Frame s b c r v) :
    phase c (words s d) (Agile.ident v) = (next s m).catalog v := by
  have ea := era_after auth effect
  have slot (x : Devm) (id : Nat) : statusWords c (words s x) id 0 = sto x s.currentTarget (mapSlot id 5) := by
    simp only [statusWords, hash, status]
    rw [atOffset s x, Nat.add_zero]
    rfl
  refine reset_catalog (next := .reusable (cdw s 100)) pre frame.named frame.bounded
    (by rw [ea.2.1]; exact ea.2.2) ?_ ?_
  · simp only [statusRetired, Field.read, slot, Nat.reduceMul]
    by_cases h : Agile.ident v = cdw s 100
    · rw [h, effect.retired]
    · rw [effect.other _ (frame.admission h)]
  · simp only [statusAdmitted, Field.read, slot, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
    by_cases h : Agile.ident v = cdw s 100
    · rw [ite_eq_left (show Agile.ident v = Agile.ident (.reusable (cdw s 100)) from h), h, effect.admitted,
        ea.2.1]
    · rw [ite_eq_right (show ¬ Agile.ident v = Agile.ident (.reusable (cdw s 100)) from h),
        effect.other _ (frame.admission h)]

private theorem next_kind (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (frame : Frame s b c r v)
    (enabled : (next s m).catalog v = .enabled) :
    (profileOf c (words s d) (Agile.ident v)).oneTime = Agile.kind v := by
  change Agile.afterReset m.catalog (.reusable (cdw s 100)) v = .enabled at enabled
  have eq : v = .reusable (cdw s 100) := by
    unfold Agile.afterReset Agile.only at enabled
    by_cases h : v = .reusable (cdw s 100)
    · exact h
    · simp only [h, ↓reduceIte] at enabled
      split at enabled <;> cases enabled
  subst v
  have reusable := auth.guarded.reusable
  rw [profileWord_eq hash] at reusable
  have same : (profileOf c (words s d) (cdw s 100)).oneTime = (profileOf c (words s b) (cdw s 100)).oneTime := by
    unfold profileOf
    split
    · rfl
    · simp only [tableProfile, oneTime, profiles, Field.read, hash]
      have keep : words s d (mapSlot (cdw s 100) 4 + 5) = words s b (mapSlot (cdw s 100) 4 + 5) :=
        effect.other _ (frame.profile rfl)
      rw [atOffset s d, atOffset s b, keep]
  exact same.trans reusable

/-- The post-state represents the model's state after the reset, under the codec with the
new plan hash and the successor's stamp. -/
theorem preserve_reset (hash : c.slot = mapSlot) (heads : HeadCodec s c)
    (auth : Authorized s b) (effect : Effect s b d)
    (pre : RepAt c (words s b) m r v) (frame : Frame s b c r v) :
    RepAt (nextCodec s b c) (words s d) (next s m) r v := by
  have ea := era_after auth effect
  obtain ⟨ep,count,digest⟩ := group_view (m := m) hash auth effect heads frame
  refine ⟨ea.2.1,?_,ep,count,digest,next_live (c := c) (m := m) hash auth effect frame,
    next_catalog (c := c) hash auth effect pre frame,next_kind (c := c) (m := m) hash auth effect frame⟩
  have stored : era.read (words s d) ≠ 0 := by
    have := eraWord_pos (sto b s.currentTarget)
    rw [eraOf_words] at ea
    omega
  rw [planOf_stored _ _ stored]
  show Flat.Storage.planHash.read (words s d) = (nextCodec s b c).plan (plan s)
  rw [nextCodec_plan]
  simp only [Flat.Storage.planHash, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  rw [effect.plan]
  exact Nat.mod_eq_of_lt (by unfold Reset.planHash; exact Hk_lt _)

end Blanc.Lift.FlatSafeOwner.Reset
