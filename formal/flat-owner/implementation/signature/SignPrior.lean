import FlatV.SignQuery

/-! Relate the row selected by the envelope to its registration and the
permission for this caller and message or transaction. -/
namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {v : Scheme}
    {k : Credential} {g : Local.Group}

structure Prior (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (k : Credential) (g : Local.Group) : Prop where
  plan : words s b 1 = c.plan m.ledger.current.base.era
  stamp : (voter s b).stamp = c.stamp m.ledger (signer s) g
  profile : (voter s b).id = Agile.ident (scheme k.key)
  material : (voter s b).material = keyMaterial k.key
  height : (voter s b).height = Edit.keyHeight k.key
  start : ∀ v root start height, k.key = .wots v root start height → (voter s b).start = start ∧ height ≠ 0

private def decoded (chain : Nat) (r : RowData) : Credential :=
  let key := if r.height = 0 then Key.reusable r.id r.material
    else Key.wots r.id r.material r.start r.height
  ⟨key, {
    manage := r.rights.testBit 0, rotateSelf := r.rights.testBit 1, issueTree := r.rights.testBit 2,
    tx := r.rights.testBit 3, msg := r.rights.testBit 4, recover := r.rights.testBit 5,
    scope := if r.scope = 0 then .all else .one ⟨chain, r.scope⟩}⟩

private theorem decoded_voter (hash : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (src : RepAt c (words s b) m (signer s) v)
    (found : Agile.row m (signer s) = some (k,g)) : k = decoded (chainOf s) (voter s b) := by
  have liveKey := src.credential
  rw [found,Option.map_some] at liveKey
  dsimp only [live] at liveKey
  split at liveKey
  · rename_i current
    have key := (Prod.mk.inj (Option.some.inj liveKey)).1
    rw [← key,chain]
    have nested (w : Flat.Storage.Words) (i : Nat) (hi : i < 2^256) :
        atSlot w 0 i = w i := by simp only [atSlot,Nat.zero_add,Nat.mod_eq_of_lt hi]
    have word (i : Nat) : words s b i % 2^256 = words s b i := Nat.mod_eq_of_lt (sto_lt ..)
    simp only [credential,voter,lookupData,rowHead,rowWords,groupWords,hash,rows,groups,headSlot,rowId_signer,
      rowKey,rowEra,rowEpoch,headEpoch,era,Field.read,profile,material,scope,Flat.Storage.start,height,rights,
      rowData,atOffset,Nat.div_one,Nat.mul_zero,Nat.pow_zero,nested _ 0 (by decide),nested _ 1 (by decide),
      nested _ 2 (by decide),Nat.reduceMul,Nat.add_zero,word] at current ⊢
    simp only [signer] at current
    simp only [current.1,current.2,↓reduceIte]
    rfl
  · contradiction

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
    r.height = Edit.keyHeight (decoded chain r).key ∧
    ∀ v root start height, (decoded chain r).key = .wots v root start height → r.start = start ∧ height ≠ 0 := by
  by_cases zero : r.height = 0
  · simp [decoded,zero,Edit.keyHeight]
  simp [decoded,zero,Edit.keyHeight]
  exact fun _ _ _ _ _ _ same h => ⟨same,by omega⟩

/-- A stale or absent row would have zero rights, so the bit check
alone suffices to establish existence in the represented state. -/
theorem prior (hash : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (src : RepAt c (words s b) m (signer s) v) (allow : Allowed s b) :
    ∃ k g, Agile.row m (signer s) = some (k,g) ∧ Prior s b c m k g ∧ permits k.rights (query s g) = true := by
  have corr := row_corresponds (s := s) (b := b) hash (rowId_signer s) rfl
  cases found : Agile.row m (signer s) with
  | none =>
    simp only [src.credential,found,Option.map_none] at corr
    have empty : voter s b = blank := corr
    have right := allow.right
    rw [empty] at right
    exact (right (Nat.zero_and _)).elim
  | some pair =>
    obtain ⟨k,g⟩ := pair
    simp only [src.credential,found,Option.map_some] at corr
    obtain ⟨id,_,stamp,material,_⟩ := corr
    have plan := src.plan
    simp only [planHash,Field.read,Nat.div_one,Nat.reduceMul,Nat.reducePow] at plan
    erw [Nat.mod_eq_of_lt (sto_lt ..)] at plan
    have decodedKey := decoded_voter hash chain src found
    refine ⟨k,g,rfl,⟨plan,stamp,id,material,?_,?_⟩,?_⟩ <;> rw [decodedKey]
    · exact (params _ _).1
    · exact (params _ _).2
    exact permitted allow

end Blanc.Lift.FlatSafeOwner.Sign
