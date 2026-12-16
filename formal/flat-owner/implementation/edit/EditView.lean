import FlatV.EditEffect
import FlatV.EditJournal

/-! `rowAt` read as the layout's `live`: the credential a live row decodes to is the one its
loaded fields name, and a row `rowAt` returns blank is absent. Covers the computed genesis row. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {m : Agile.State}

/-- The credential the fields of a loaded row name (`_load` then the layout's decoding). -/
def rowCredential (chain : Nat) (x : RowData) : Credential :=
  ⟨if x.height = 0 then .reusable x.id x.material else .wots x.id x.material x.start x.height,
    { manage := x.rights.testBit 0, rotateSelf := x.rights.testBit 1, issueTree := x.rights.testBit 2,
      tx := x.rights.testBit 3, msg := x.rights.testBit 4, recover := x.rights.testBit 5,
      scope := if x.scope = 0 then .all else .one ⟨chain, x.scope⟩ }⟩

/-- `rowAt`'s answer as a model row: a zero era is the blank row. -/
def viewLive (chain : Nat) (x : RowData) : Option (Credential × Nat) :=
  if x.era = 0 then none else some (rowCredential chain x, x.stamp)

/-- `rowAt(z)` is the layout's `live` row, every field included. -/
theorem live_view {z : Nat} (hash : c.slot = mapSlot)
    (key : genesisMaterial s b = c.genesis) (origin : genesisStampOf s c.genesis = c.genesisStamp)
    (id : rowId r = z) (group : r.group = z / 2^64) (hz : z < 2^128) :
    live c (words s b) r = viewLive c.chain (rowView s b z) := by
  have hid : r.id = z % 2^64 := by
    unfold rowId at id
    omega
  have hzz : z % 2^128 = z := Nat.mod_eq_of_lt hz
  have hg : z / 2^64 % 2^64 = r.group := by omega
  simp only [Nat.reducePow] at hzz hg hid
  have hera := eraOf_words s b
  have hera' : eraOf (sto b s.currentTarget) = eraWord (sto b s.currentTarget) := eraOf_words s b
  have ew := eraWord_pos (sto b s.currentTarget)
  have hepoch : headEpoch.read (groupWords c (words s b) r.group) = storedEpoch (sto b s.currentTarget) z := by
    simp only [headEpoch, Field.read, groupWords, groups, hash, atOffset, hera]
    simp only [storedEpoch, headSlot, words, Nat.reducePow, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.reduceMul, hg]
  have hgen : genesisRow (words s b) r ↔ genesisFlag (sto b s.currentTarget) z (eraWord (sto b s.currentTarget)) := by
    have ew2 : eraWord (sto b s.currentTarget) % 18446744073709551616 = eraWord (sto b s.currentTarget) :=
      Nat.mod_eq_of_lt ew.2
    simp only [genesisRow, genesisFlag, rootWritten, Field.read, words, hera', Nat.reducePow,
      Nat.reduceMul, hzz, ew2]
    constructor
    · rintro ⟨a1,a2,a3,a4⟩
      refine ⟨?_,a3,a4⟩
      unfold rowId at id
      omega
    · rintro ⟨a1,a3,a4⟩
      refine ⟨?_,?_,a3,a4⟩ <;> omega
  have hcr : created.read (words s b) = createdWord (sto b s.currentTarget) := by
    simp only [created, Field.read, createdWord, words, Nat.reducePow, Nat.reduceMul]
  by_cases g : genesisRow (words s b) r
  · have gf := hgen.mp g
    have one : eraWord (sto b s.currentTarget) = 1 := by
      have := gf.2.1
      have ew2 : eraWord (sto b s.currentTarget) % 2^64 = eraWord (sto b s.currentTarget) :=
        Nat.mod_eq_of_lt ew.2
      rw [ew2] at this
      exact this
    have gf1 : genesisFlag (sto b s.currentTarget) z 1 := one ▸ gf
    by_cases cr : createdWord (sto b s.currentTarget) = 0
    · have none : live c (words s b) r = none := by
        apply stale
        left
        simp only [rowTag, ite_eq_left g, hcr, cr, ↓reduceIte, hera, one]
        decide
      rw [none]
      have view : rowView s b z = blank := by
        simp only [rowView, rawRow, one, ite_eq_left gf1, cr, ↓reduceIte]
        split <;> rfl
      rw [view]
      rfl
    by_cases ep : storedEpoch (sto b s.currentTarget) z = 0
    · rw [genesis_live c (words s b) r g (by rw [hcr]; exact cr) (by rw [hepoch]; exact ep)]
      have view : rowView s b z = genesisData s b := by
        simp only [rowView, rawRow, one, ite_eq_left gf1, ite_eq_right cr, ep]
        rw [ite_eq_left]
        simp only [genesisData]
        decide
      rw [view]
      simp only [viewLive, rowCredential, genesisData, key, origin]
      rfl
    · have none : live c (words s b) r = none := by
        apply stale
        right
        simp only [rowTag, ite_eq_left g, hcr, ite_eq_right cr, hepoch]
        exact Ne.symm ep
      rw [none]
      have view : rowView s b z = blank := by
        simp only [rowView, rawRow, one, ite_eq_left gf1, ite_eq_right cr]
        rw [ite_eq_right]
        intro h
        simp only [genesisData] at h
        exact ep (by omega)
      rw [view]
      rfl
  · have gf : ¬ genesisFlag (sto b s.currentTarget) z (eraWord (sto b s.currentTarget)) := fun h => g (hgen.mpr h)
    have rw3 : ∀ i, rowWords c (words s b) r i = sto b s.currentTarget (mapSlot z 3 + i) := by
      intro i
      simp only [rowWords, hash, rows, id]
      exact atOffset s b _ i
    have smod (i : Nat) : sto b s.currentTarget i % 2^256 = sto b s.currentTarget i :=
      Nat.mod_eq_of_lt (sto_lt ..)
    have field (f : Field) : f.read (rowWords c (words s b) r) =
        sto b s.currentTarget (mapSlot z 3 + f.slot) / 2 ^ (8 * f.offset) % 2 ^ (8 * f.size) := by
      simp only [Field.read, rw3]
    have hz' : z % 2^128 = z := Nat.mod_eq_of_lt hz
    have view : rowView s b z = (let x := loadData (sto b s.currentTarget) (mapSlot z 3)
        if x.era % 2^64 = eraWord (sto b s.currentTarget) ∧ x.epoch % 2^64 = storedEpoch (sto b s.currentTarget) z
        then x else blank) := by
      simp only [rowView, rawRow, ite_eq_right gf, hz']
    have hE : rowEra.read (rowWords c (words s b) r) =
        (loadData (sto b s.currentTarget) (mapSlot z 3)).era % 2^64 := by
      rw [field]
      simp only [rowEra, loadData, Nat.mod_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    have hP : rowEpoch.read (rowWords c (words s b) r) =
        (loadData (sto b s.currentTarget) (mapSlot z 3)).epoch % 2^64 := by
      rw [field]
      simp only [rowEpoch, loadData, Nat.mod_mod, Nat.reduceMul]
    by_cases t : rowEra.read (rowWords c (words s b) r) = eraOf (words s b) ∧
        rowEpoch.read (rowWords c (words s b) r) = headEpoch.read (groupWords c (words s b) r.group)
    · rw [live_stored c (words s b) r g, ite_eq_left t]
      have t' : (loadData (sto b s.currentTarget) (mapSlot z 3)).era % 2^64 = eraWord (sto b s.currentTarget) ∧
          (loadData (sto b s.currentTarget) (mapSlot z 3)).epoch % 2^64 = storedEpoch (sto b s.currentTarget) z := by
        rw [← hE, ← hP, ← hera, ← hepoch]
        exact t
      have hv : rowView s b z = loadData (sto b s.currentTarget) (mapSlot z 3) := by
        rw [view]
        dsimp only
        rw [ite_eq_left t']
      rw [hv]
      have eraNZ : (loadData (sto b s.currentTarget) (mapSlot z 3)).era ≠ 0 := by
        intro h0
        have := t'.1
        rw [h0] at this
        omega
      unfold viewLive
      rw [ite_eq_right eraNZ]
      have hB : builtin.read (rowWords c (words s b) r) =
          sto b s.currentTarget (mapSlot z 3 + 2) / 2^240 % 256 := by
        rw [field]; rfl
      have hSP : storedProfile.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 4) := by
        rw [field]
        simp only [storedProfile, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        exact smod _
      have hM : material.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3) := by
        rw [field]
        simp only [material, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]
        exact smod _
      have hS : rowStamp.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 1) := by
        rw [field]
        simp only [rowStamp, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        exact smod _
      have hR : rights.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) / 2^232 % 256 := by
        rw [field]; rfl
      have hH : height.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) / 2^224 % 256 := by
        rw [field]; rfl
      have hSt : start.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) / 2^160 % 2^64 := by
        rw [field]; rfl
      have hSc : scope.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) % 2^160 := by
        rw [field]
        simp only [scope, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
      simp only [credential, rowCredential, profileId, hB, hSP, hM, hS, hR, hH, hSt, hSc, loadData]
      rfl
    · rw [live_stored c (words s b) r g, ite_eq_right t]
      have hv : rowView s b z = blank := by
        rw [view]
        dsimp only
        rw [ite_eq_right]
        intro t'
        apply t
        rw [hE, hP, hera, hepoch]
        exact t'
      rw [hv]
      rfl

theorem rowCredential_ident (chain : Nat) (x : RowData) :
    Agile.ident (scheme (rowCredential chain x).key) = x.id := by
  unfold rowCredential
  split <;> rfl

theorem rowCredential_material (chain : Nat) (x : RowData) :
    keyMaterial (rowCredential chain x).key = x.material := by
  unfold rowCredential
  split <;> rfl

theorem rowCredential_height (chain : Nat) (x : RowData) :
    keyHeight (rowCredential chain x).key = x.height := by
  unfold rowCredential
  split
  · rename_i h
    exact h.symm
  · rfl

theorem rowCredential_kind (chain : Nat) (x : RowData) :
    Agile.kind (scheme (rowCredential chain x).key) = decide (x.height ≠ 0) := by
  unfold rowCredential
  split
  · rename_i h
    simp [h, scheme, Agile.kind]
  · rename_i h
    simp [h, scheme, Agile.kind]

/-- A model row that the pre-state represents is the row `rowAt` reads: a nonzero era, the
credential its fields name and its stamp. -/
theorem view_row {z : Nat} {k : Credential} {g : Local.Group} {v : Scheme} (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (id : rowId r = z) (group : r.group = z / 2^64) (hz : z < 2^128)
    (rep : RepAt c (words s b) m r v) (row : Agile.row m r = some (k,g)) :
    (rowView s b z).era ≠ 0 ∧ rowCredential c.chain (rowView s b z) = k ∧
      (rowView s b z).stamp = c.stamp m.ledger r g := by
  have h := (live_view hash genesis.key genesis.stamp id group hz).symm.trans rep.credential
  rw [row, Option.map_some] at h
  unfold viewLive at h
  split at h
  · cases h
  · rename_i e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨e, h.1, h.2⟩

/-- An empty model row reads as a row with era zero. -/
theorem view_none {z : Nat} {v : Scheme} (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (id : rowId r = z) (group : r.group = z / 2^64) (hz : z < 2^128)
    (rep : RepAt c (words s b) m r v) (row : Agile.row m r = none) : (rowView s b z).era = 0 := by
  have h := (live_view hash genesis.key genesis.stamp id group hz).symm.trans rep.credential
  rw [row, Option.map_none] at h
  unfold viewLive at h
  split at h
  · assumption
  · cases h

/-- `planHash()` as the bytecode computes it is the layout's plan. -/
theorem planWord_view (genesis : GenesisOf s b c) : planWord s b % 2^256 = planOf c (words s b) := by
  unfold planWord planOf
  by_cases z : sto b s.currentTarget 0 % 2^64 = 0
  · have z' : era.read (words s b) = 0 := by
      simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
      exact z
    rw [ite_eq_left z, ite_eq_left z', genesis.key, Nat.mod_eq_of_lt (by unfold genesisPlanOf; exact Hk_lt _)]
    exact genesis.plan.symm
  · have z' : ¬ era.read (words s b) = 0 := by
      simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
      exact z
    rw [ite_eq_right z, ite_eq_right z']
    simp only [Flat.Storage.planHash, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]

/-- `_head(era(), z >> 64)` is the layout's head view under the history codec (the same
statement as reset's `headOf_view`, with `c.head = historyHead`). -/
theorem headOf_view (hash : c.slot = mapSlot) (key : genesisMaterial s b = c.genesis)
    (head : c.head = historyHead) (z : Nat) :
    headOf s b z = ⟨(headAt c (words s b) (z / 2^64 % 2^64)).digest,
      (headAt c (words s b) (z / 2^64 % 2^64)).epoch, (headAt c (words s b) (z / 2^64 % 2^64)).writes⟩ := by
  have gh : c.head 0 (firstGroup genesisId c.genesis) = genesisHeadOf c.genesis := by
    rw [head]
    exact historyHead_genesis _
  have hera := eraOf_words s b
  have smod (i : Nat) : sto b s.currentTarget i % 2^256 = sto b s.currentTarget i :=
    Nat.mod_eq_of_lt (sto_lt ..)
  have k0 : groupWords c (words s b) (z / 2^64 % 2^64) 0 =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64)) := by
    simp only [groupWords, groups, hash, hera]
    rw [atOffset s b]
    rfl
  have k1 : groupWords c (words s b) (z / 2^64 % 2^64) 1 =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) := by
    simp only [groupWords, groups, hash, hera]
    rw [atOffset s b]
    rfl
  have dig : headDigest.read (groupWords c (words s b) (z / 2^64 % 2^64)) =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64)) := by
    simp only [headDigest, Field.read, k0, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, smod]
  have ep : headEpoch.read (groupWords c (words s b) (z / 2^64 % 2^64)) =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) % 2^64 := by
    simp only [headEpoch, Field.read, k1, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  have wr : headWrites.read (groupWords c (words s b) (z / 2^64 % 2^64)) =
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) / 2^64 % 2^64 := by
    simp only [headWrites, Field.read, k1, Nat.reduceMul]
  have cr : created.read (words s b) = createdWord (sto b s.currentTarget) := by
    simp only [created, Field.read, createdWord, words, Nat.reducePow, Nat.reduceMul]
  unfold headOf headAt headWords
  dsimp only
  rw [dig, ep, wr, cr, hera, key, gh]
  by_cases h : eraWord (sto b s.currentTarget) = 1 ∧ z / 2^64 % 2^64 = 0 ∧
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) / 2^64 % 2^64 = 0 ∧
      sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) % 2^64 = 0 ∧
      createdWord (sto b s.currentTarget) ≠ 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.live_view
