import FlatV.SignQuery

/-! Relate the row selected by the envelope to its registration and the
permission for this caller and message or transaction. `rowAt` computes row 0's
genesis row from the member's code, so the codec must name that key (`GenesisOf`). -/
namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {v : Scheme}
    {k : Credential} {g : Local.Group} {r : Agile.Row}

/-- The height of a key (edit's `keyHeight`). -/
def keyHeight : Key → Nat
  | .reusable .. => 0
  | .wots _ _ _ n => n

structure Prior (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (k : Credential) (g : Local.Group) : Prop where
  plan : planWord s b % 2^256 = c.plan m.ledger.current.base.era
  stamp : (voter s b).stamp = c.stamp m.ledger (signer s) g
  profile : (voter s b).id = Agile.ident (scheme k.key)
  material : (voter s b).material = keyMaterial k.key
  height : (voter s b).height = keyHeight k.key
  start : ∀ v root start height, k.key = .wots v root start height → (voter s b).start = start ∧ height ≠ 0

/-- The credential a row's fields encode. -/
def decoded (chain : Nat) (r : RowData) : Credential :=
  let key := if r.height = 0 then Key.reusable r.id r.material
    else Key.wots r.id r.material r.start r.height
  ⟨key, {
    manage := r.rights.testBit 0, rotateSelf := r.rights.testBit 1, issueTree := r.rights.testBit 2,
    tx := r.rights.testBit 3, msg := r.rights.testBit 4, recover := r.rights.testBit 5,
    scope := if r.scope = 0 then .all else .one ⟨chain, r.scope⟩}⟩

/-- `rowAt(z)` decodes to the layout's live credential, with its stamp; a row the layout does not
count reads as the blank row. -/
theorem row_decoded {z : Nat} (hash : c.slot = mapSlot)
    (key : genesisMaterial s b = c.genesis) (origin : genesisStampOf s c.genesis = c.genesisStamp)
    (id : rowId r = z) (group : r.group = z / 2^64) (hz : z < 2^128) :
    match live c (words s b) r with
    | none => rowView s b z = blank
    | some (k,stamp) => k = decoded c.chain (rowView s b z) ∧ (rowView s b z).stamp = stamp := by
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
      simp only [rowView, rawRow, one, ite_eq_left gf1, cr, ↓reduceIte]
      split <;> rfl
    by_cases ep : storedEpoch (sto b s.currentTarget) z = 0
    · rw [genesis_live c (words s b) r g (by rw [hcr]; exact cr) (by rw [hepoch]; exact ep)]
      have view : rowView s b z = genesisData s b := by
        simp only [rowView, rawRow, one, ite_eq_left gf1, ite_eq_right cr, ep]
        rw [ite_eq_left]
        simp only [genesisData]
        decide
      rw [view]
      dsimp only
      refine ⟨?_,?_⟩
      · simp only [decoded, genesisData, firstKey, key, genesisId]
        rfl
      · simp only [genesisData, key, origin]
    · have none : live c (words s b) r = none := by
        apply stale
        right
        simp only [rowTag, ite_eq_left g, hcr, ite_eq_right cr, hepoch]
        exact Ne.symm ep
      rw [none]
      simp only [rowView, rawRow, one, ite_eq_left gf1, ite_eq_right cr]
      rw [ite_eq_right]
      intro h
      simp only [genesisData] at h
      exact ep (by omega)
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
      dsimp only
      rw [view]
      dsimp only
      rw [ite_eq_left t']
      have hB : builtin.read (rowWords c (words s b) r) =
          sto b s.currentTarget (mapSlot z 3 + 2) / 2^240 % 256 := by
        rw [field]; rfl
      have hSP : storedProfile.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 4) := by
        rw [field]
        simp only [storedProfile, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        exact smod _
      have hM : Flat.Storage.material.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3) := by
        rw [field]
        simp only [Flat.Storage.material, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]
        exact smod _
      have hS : rowStamp.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 1) := by
        rw [field]
        simp only [rowStamp, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        exact smod _
      have hR : Flat.Storage.rights.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) / 2^232 % 256 := by
        rw [field]; rfl
      have hH : Flat.Storage.height.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) / 2^224 % 256 := by
        rw [field]; rfl
      have hSc : Flat.Storage.scope.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) % 2^160 := by
        rw [field]
        simp only [Flat.Storage.scope, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      have hSt : Flat.Storage.start.read (rowWords c (words s b) r) =
          sto b s.currentTarget (mapSlot z 3 + 2) / 2^160 % 2^64 := by
        rw [field]; rfl
      have hId : profileId (rowWords c (words s b) r) = (loadData (sto b s.currentTarget) (mapSlot z 3)).id := by
        unfold profileId
        rw [hB, hSP]
        rfl
      refine ⟨?_,?_⟩
      · unfold credential decoded
        rw [hR, hSc, hH, hSt, hM, hId]
        rfl
      · rw [hS]
        rfl
    · rw [live_stored c (words s b) r g, ite_eq_right t]
      dsimp only
      rw [view]
      dsimp only
      rw [ite_eq_right]
      intro t'
      apply t
      rw [hE, hP, hera, hepoch]
      exact t'

private theorem hasBit {mask i : Nat} (h : mask &&& 2^i ≠ 0) : mask.testBit i = true := by
  rw [Nat.and_two_pow] at h
  cases eq : mask.testBit i
  · simp [eq] at h
  · rfl

private theorem permitted (allow : Allowed s b) :
    permits (decoded (chainOf s) (voter s b)).rights (query s g) = true := by
  have right := allow.right
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rcases allow.scope with all | exactScope
    · simp [decoded,all,query,Scope.allows]
    · simp [decoded,exactScope,allow.caller,query,Scope.allows,wallet]
  · by_cases msg : kind s = 2
    · simp only [query,purpose,ite_eq_left msg] at right ⊢
      exact hasBit (i := 4) right
    simp only [query,purpose,ite_eq_right msg] at right ⊢
    exact hasBit (i := 3) right

private theorem params (chain : Nat) (r : RowData) :
    r.height = keyHeight (decoded chain r).key ∧
    ∀ v root start height, (decoded chain r).key = .wots v root start height → r.start = start ∧ height ≠ 0 := by
  by_cases zero : r.height = 0
  · simp [decoded,zero,keyHeight]
  simp [decoded,zero,keyHeight]
  exact fun _ _ _ _ _ _ same h => ⟨same,by omega⟩

/-- The plan word the statements hash is the model's current plan. -/
theorem plan_word (genesis : GenesisOf s b c) (src : RepAt c (words s b) m r v) :
    planWord s b % 2^256 = c.plan m.ledger.current.base.era := by
  rw [← src.plan]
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
    simp only [planHash, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]

/-- A stale or absent row would have zero rights, so the bit check
alone suffices to establish existence in the represented state. -/
theorem prior (hash : c.slot = mapSlot) (chain : c.chain = chainOf s) (genesis : GenesisOf s b c)
    (hr : row s < 2^128) (src : RepAt c (words s b) m (signer s) v) (allow : Allowed s b) :
    ∃ k g, Agile.row m (signer s) = some (k,g) ∧ Prior s b c m k g ∧ permits k.rights (query s g) = true := by
  have corr := row_decoded (s := s) (b := b) hash genesis.key genesis.stamp (rowId_signer s) rfl hr
  cases found : Agile.row m (signer s) with
  | none =>
    simp only [src.credential,found,Option.map_none] at corr
    have right := allow.right
    rw [voter,corr] at right
    exact (right (Nat.zero_and _)).elim
  | some pair =>
    obtain ⟨k,g⟩ := pair
    simp only [src.credential,found,Option.map_some] at corr
    obtain ⟨decodedKey,stamp⟩ := corr
    rw [chain] at decodedKey
    have ident : (voter s b).id = Agile.ident (scheme k.key) := by
      rw [decodedKey]
      unfold decoded
      dsimp only
      split <;> rfl
    have mat : (voter s b).material = keyMaterial k.key := by
      rw [decodedKey]
      unfold decoded
      dsimp only
      split <;> rfl
    refine ⟨k,g,rfl,⟨plan_word genesis src,stamp,ident,mat,?_,?_⟩,?_⟩ <;> rw [decodedKey]
    · exact (params _ _).1
    · exact (params _ _).2
    exact permitted allow

end Blanc.Lift.FlatSafeOwner.Sign
