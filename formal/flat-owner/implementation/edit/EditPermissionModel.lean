import FlatV.EditModel

/-! Connect the compiled permission check to the group-local operation. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State}
  {v w : Scheme} {k : Credential} {g : Local.Group}

private def decodedRights (chain mask addr : Nat) : Rights :=
  { manage := mask.testBit 0, rotateSelf := mask.testBit 1, issueTree := mask.testBit 2,
    tx := mask.testBit 3, msg := mask.testBit 4, recover := mask.testBit 5,
    scope := if addr = 0 then .all else .one ⟨chain, addr⟩ }

private theorem actor_rights (hash : c.slot = mapSlot)
    (issuer : RepAt c (words s b) m (actor s) v)
    (found : Agile.row m (actor s) = some (k,g)) :
    k.rights = decodedRights c.chain (lookup s b 4).rights (lookup s b 4).scope := by
  have liveKey := issuer.credential
  rw [found,Option.map_some] at liveKey
  dsimp only [live] at liveKey
  split at liveKey
  · rename_i current
    have key := (Prod.mk.inj (Option.some.inj liveKey)).1
    rw [← key]
    change _ = decodedRights _ (lookupData (words s b) (cdw s 4)).rights
      (lookupData (words s b) (cdw s 4)).scope
    have nested (w : Flat.Storage.Words) : atSlot w 0 2 = w 2 := by
      simp only [atSlot,Nat.zero_add,Nat.mod_eq_of_lt (by decide : 2 < 2^256)]
    simp only [credential,lookupData,rowHead,rowWords,groupWords,hash,Flat.Storage.rows,groups,headSlot,rowId_actor,
      rowKey,rowEra,rowEpoch,headEpoch,era,Field.read,scope,rights,rowData,atOffset,
      Nat.div_one,Nat.mul_zero,Nat.pow_zero,nested,Nat.reduceMul] at current ⊢
    simp only [actor] at current
    simp only [current.1,current.2,↓reduceIte]
    rfl
  · contradiction

/-- Release rights depend only on the two authority bits. -/
theorem actor_can_release (hash : c.slot = mapSlot)
    (issuer : RepAt c (words s b) m (actor s) v)
    (found : Agile.row m (actor s) = some (k,g))
    (power : (lookup s b 4).rights = 32 ∨ (lookup s b 4).rights.testBit 0 = true) :
    k.rights.canRelease = true := by
  rw [actor_rights hash issuer found]
  rcases power with recover | manager
  · rw [recover]
    rfl
  simp [Rights.canRelease,decodedRights,manager]

private theorem target_empty (hash : c.slot = mapSlot)
    (atTarget : RepAt c (words s b) m (target s) w)
    (stamps : ∀ a h, Agile.row m (target s) = some (a,h) → c.stamp m.ledger (target s) h ≠ 0)
    (empty : (lookup s b 36).stamp = 0) : Agile.row m (target s) = none := by
  cases h : Agile.row m (target s) with
  | none => rfl
  | some pair =>
    obtain ⟨a,t⟩ := pair
    have corr := row_corresponds (s := s) (b := b) hash (rowId_target s) rfl
    simp only [atTarget.credential,h,Option.map_some] at corr
    exact (stamps _ _ h (corr.2.2.1.symm.trans empty)).elim

/-- Deletion requires a nonzero prior stamp. A missing model row
would have produced a blank lookup, without any hash assumption. -/
theorem edit_delete_present (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot)
    (atTarget : RepAt c (words s b) m (target s) w) :
    (Agile.row m (target s)).isSome = true := by
  cases h : Agile.row m (target s) with
  | some _ => rfl
  | none =>
    have corr := row_corresponds (s := s) (b := b) hash (rowId_target s) rfl
    simp only [atTarget.credential,h,Option.map_none] at corr
    have occupied := (edit_delete image fresh fork sel zero run).1.occupied
    exact (occupied (congrArg RowData.stamp corr)).elim

private theorem hasBit {mask i : Nat} (h : mask &&& 2^i ≠ 0) : mask.testBit i = true := by
  rw [Nat.and_two_pow] at h
  cases eq : mask.testBit i
  · simp [eq] at h
  · rfl

private theorem issueBits {mask : Nat} (h : mask &&& 12 = 12) :
    mask.testBit 2 = true ∧ mask.testBit 3 = true := by
  have two := congrArg (fun n => n.testBit 2) h
  have three := congrArg (fun n => n.testBit 3) h
  simp only [Nat.testBit_and,show Nat.testBit 12 2 = true by decide,
    show Nat.testBit 12 3 = true by decide,Bool.and_true] at two three
  exact ⟨two,three⟩

private theorem diff_id (other : cdw s 4 ≠ cdw s 36) (same : (actor s).group = (target s).group) :
    (actor s).id ≠ (target s).id := by
  intro eq
  apply other
  rw [← rowId_actor, ← rowId_target,rowId,rowId,same,eq]

private theorem managed (other : cdw s 4 ≠ cdw s 36) (manage : k.rights.manage = true) :
    Local.permission k (changeRequest s d m g) = true := by
  by_cases same : (actor s).group = (target s).group
  · simp [Local.permission,changeRequest,same,allowed,diff_id other same,manage]
  simp [Local.permission,changeRequest,same,manage]

private theorem installed_rights :
    (installed s d).rights = decodedRights (chainOf s)
      (Flat.Storage.rights.read (row s d (mapSlot (cdw s 36) 3)))
      (scope.read (row s d (mapSlot (cdw s 36) 3))) := rfl

private theorem rotation_permission (self : cdw s 4 = cdw s 36) (nz : keyWord s 68 0 ≠ 0)
    (rotate : k.rights.rotateSelf = true) (same : (installed s d).rights = k.rights) :
    Local.permission k (changeRequest s d m g) = true := by
  have eq : actor s = target s := by simp only [actor,target,self]
  simp [Local.permission,changeRequest,eq,allowed,replacement,nz,same,rotate]

private theorem issue_permission (other : cdw s 4 ≠ cdw s 36) (nz : keyWord s 68 0 ≠ 0)
    (group : (actor s).group = (target s).group) (empty : Agile.row m (target s) = none)
    (issue : k.rights.issueTree = true) (tx : k.rights.tx = true)
    (heightPos : 0 < height.read (row s d (mapSlot (cdw s 36) 3)))
    (mask : Flat.Storage.rights.read (row s d (mapSlot (cdw s 36) 3)) = 8)
    (account : scope.read (row s d (mapSlot (cdw s 36) 3)) ≠ 0)
    (accountOK : k.rights.scope.allows ⟨chainOf s,scope.read (row s d (mapSlot (cdw s 36) 3))⟩ = true) :
    Local.permission k (changeRequest s d m g) = true := by
  unfold Agile.row at empty
  simp [Local.permission,changeRequest,group,allowed,diff_id other group,replacement,nz,empty,canIssue,
    installed,credential,mask,account,heightPos.ne',issue,tx,accountOK,Credential.treeFor,heightPos,payment]
  exact .inr (by decide)

/-- Coverage of the queried rows suffices. Only limited issuance needs the
nonzero stamp premise, and only self-deletion needs the blank hash premise. -/
theorem edit_permission_model (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (issuer : RepAt c (words s b) m (actor s) v)
    (atTarget : RepAt c (words s b) m (target s) w)
    (found : Agile.row m (actor s) = some (k,g))
    (stamps : ∀ a h, Agile.row m (target s) = some (a,h) → c.stamp m.ledger (target s) h ≠ 0)
    (unique : Hk (editKeyBytes s) = Hk (List.replicate 192 0) → editKeyBytes s = List.replicate 192 0) :
    Local.permission k (changeRequest s d m g) = true := by
  have rights := actor_rights hash issuer found
  rw [chain] at rights
  have manager (bit : (lookup s b 4).rights &&& 1 ≠ 0) : k.rights.manage = true := by
    rw [rights]
    exact hasBit (i := 0) bit
  by_cases zero : keyWord s 68 0 = 0
  · obtain ⟨other,bit⟩ := delete_authority image fresh fork sel zero unique run
    exact managed other (manager bit)
  by_cases self : cdw s 4 = cdw s 36
  · obtain ⟨bit,mask,account⟩ := edit_rotation image fresh fork sel apart zero self run
    refine rotation_permission self zero ?_ ?_
    · rw [rights]
      exact hasBit (i := 1) bit
    rw [installed_rights,mask,account,rights]
  by_cases limited : (lookup s b 4).rights &&& 1 = 0
  · obtain ⟨group,empty,bits,heightPos,_,mask,account,scopeOK,_⟩ :=
      edit_delegation image fresh fork sel apart zero self limited run
    obtain ⟨issue,tx⟩ := issueBits bits
    refine issue_permission self zero group (target_empty hash atTarget stamps empty)
      ?_ ?_ heightPos mask account ?_
    · rw [rights]; exact issue
    · rw [rights]; exact tx
    rw [rights]
    rcases scopeOK with all | exactScope
    · simp [decodedRights,all,Scope.allows]
    · simp [decodedRights,← exactScope,account,Scope.allows]
  exact managed self (manager limited)

/-- A valid WOTS key has only the payment right. Every branch of a
permitted edit requires a management, rotation or issuance right. -/
theorem issuer_reusable (valid : k.valid = true)
    (permit : Local.permission k (changeRequest s d m g) = true) :
    Agile.kind (scheme k.key) = false := by
  obtain ⟨key,r⟩ := k
  cases key with
  | reusable => rfl
  | wots =>
    cases hs : r.scope <;> simp [Credential.valid,hs,Credential.treeFor] at valid
    obtain ⟨_,rights⟩ := valid
    subst r
    simp only [Local.permission,changeRequest] at permit
    by_cases other : (actor s).group ≠ (target s).group
    · simp [other,payment] at permit
    simp only [ite_eq_right other,allowed] at permit
    by_cases self : (actor s).id = (target s).id
    · cases h : replacement s d <;> simp [self,h,payment] at permit
    simp only [ite_eq_right self,payment,Bool.false_or] at permit
    exact (Bool.false_ne_true (limited_issue permit).2.2.1).elim

end Blanc.Lift.FlatSafeOwner.Edit
