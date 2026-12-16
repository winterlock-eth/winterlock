import FlatV.EditSigner

/-! The compiled permission check (`_allowed` over `rowAt` at entry) is the group-local
operation's permission for the model's request. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State}
  {u v : Scheme} {k : Credential} {g : Local.Group}

private def decodedRights (chain mask addr : Nat) : Rights :=
  { manage := mask.testBit 0, rotateSelf := mask.testBit 1, issueTree := mask.testBit 2,
    tx := mask.testBit 3, msg := mask.testBit 4, recover := mask.testBit 5,
    scope := if addr = 0 then .all else .one ⟨chain, addr⟩ }

private theorem signer_rights (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (hs : cdw s 4 < 2^128)
    (src : RepAt c (words s b) m (actor s) v) (row : Agile.row m (actor s) = some (k,g)) :
    k.rights = decodedRights c.chain (lookup s b 4).rights (lookup s b 4).scope := by
  obtain ⟨_, view, _⟩ := signer_view hash genesis hs src row
  rw [← view]
  rfl

/-- Release rights depend only on the two authority bits. -/
theorem actor_can_release (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (hs : cdw s 4 < 2^128)
    (src : RepAt c (words s b) m (actor s) v) (row : Agile.row m (actor s) = some (k,g))
    (power : (lookup s b 4).rights = 32 ∨ (lookup s b 4).rights.testBit 0 = true) :
    k.rights.canRelease = true := by
  rw [signer_rights hash genesis hs src row]
  rcases power with recover | manager
  · rw [recover]
    rfl
  simp [Rights.canRelease, decodedRights, manager]

private theorem target_empty (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (ht : cdw s 36 < 2^128)
    (dst : RepAt c (words s b) m (target s) u)
    (stamps : ∀ a h, Agile.row m (target s) = some (a,h) → c.stamp m.ledger (target s) h ≠ 0)
    (empty : (lookup s b 36).stamp = 0) : Agile.row m (target s) = none := by
  cases h : Agile.row m (target s) with
  | none => rfl
  | some pair =>
    obtain ⟨a,t⟩ := pair
    have st := (view_row hash genesis (rowId_target s) rfl ht dst h).2.2
    exact absurd (st.symm.trans empty) (stamps a t h)

/-- Deletion requires a nonzero prior stamp: a missing model row would have read blank. -/
theorem edit_delete_present (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (dst : RepAt c (words s b) m (target s) u) :
    (Agile.row m (target s)).isSome = true := by
  cases h : Agile.row m (target s) with
  | some _ => rfl
  | none =>
    have ht := (edit_bounds image fresh fork sel run).2.1
    have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_target s) rfl ht
    simp only [dst.credential, h, Option.map_none] at corr
    obtain ⟨_, r⟩ := edit_delete image fresh fork sel zero run
    exact absurd (congrArg RowData.stamp corr) r.occupied

private theorem hasBit {mask i : Nat} (h : mask &&& 2^i ≠ 0) : mask.testBit i = true := by
  rw [Nat.and_two_pow] at h
  cases eq : mask.testBit i
  · simp [eq] at h
  · rfl

private theorem issueBits {mask : Nat} (h : mask &&& 12 = 12) :
    mask.testBit 2 = true ∧ mask.testBit 3 = true := by
  have two := congrArg (fun n => n.testBit 2) h
  have three := congrArg (fun n => n.testBit 3) h
  simp only [Nat.testBit_and, show Nat.testBit 12 2 = true by decide,
    show Nat.testBit 12 3 = true by decide, Bool.and_true] at two three
  exact ⟨two, three⟩

private theorem diff_id (other : cdw s 4 ≠ cdw s 36) (same : (actor s).group = (target s).group) :
    (actor s).id ≠ (target s).id := by
  intro eq
  apply other
  rw [← rowId_actor, ← rowId_target, rowId, rowId, same, eq]

private theorem managed (other : cdw s 4 ≠ cdw s 36) (manage : k.rights.manage = true) :
    Local.permission k (changeRequest s d m g) = true := by
  by_cases same : (actor s).group = (target s).group
  · simp [Local.permission, changeRequest, same, allowed, diff_id other same, manage]
  simp [Local.permission, changeRequest, same, manage]

private theorem rotation_permission (self : cdw s 4 = cdw s 36) (nz : keyWord s 68 0 ≠ 0)
    (rotate : k.rights.rotateSelf = true) (same : (installed s d).rights = k.rights) :
    Local.permission k (changeRequest s d m g) = true := by
  have eq : actor s = target s := by simp only [actor, target, self]
  simp [Local.permission, changeRequest, eq, allowed, replacement, nz, same, rotate]

/-- `_valid` on a key with nonzero height: a one-time key with the payment right on its account. -/
private theorem one_time {x : Devm} (chain : Nat) (v : ValidEnrollment s x 68) (tree : keyWord s 68 128 ≠ 0) :
    rowCredential chain (submitted s) =
      ⟨.wots (keyWord s 68 0) (keyWord s 68 32) (keyWord s 68 96) (keyWord s 68 128),
        payment ⟨chain, keyWord s 68 64⟩⟩ ∧ 0 < keyWord s 68 64 ∧ 0 < keyWord s 68 128 := by
  rcases v.kind with ⟨_, pos, _, tx, specific, _⟩ | ⟨_, flat, _, _⟩
  · refine ⟨?_, specific, pos⟩
    simp only [rowCredential, submitted, ite_eq_right pos.ne', tx, ite_eq_right specific.ne']
    rfl
  · exact absurd flat tree

/-- Coverage of the issuer and target rows suffices. Only delegated issuance needs the
nonzero-stamp premise, and only deletion needs the blank-hash premise. -/
theorem edit_permission_model (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (sep : Separated s b)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (genesis : GenesisOf s b c) (src : RepAt c (words s b) m (actor s) v)
    (dst : RepAt c (words s b) m (target s) u) (row : Agile.row m (actor s) = some (k,g))
    (stamps : ∀ a h, Agile.row m (target s) = some (a,h) → c.stamp m.ledger (target s) h ≠ 0)
    (unique : BlankUnique s) :
    Local.permission k (changeRequest s d m g) = true := by
  obtain ⟨hs, ht, _⟩ := edit_bounds image fresh fork sel run
  have rights := signer_rights hash genesis hs src row
  rw [chain] at rights
  have manager (bit : (lookup s b 4).rights &&& 1 ≠ 0) : k.rights.manage = true := by
    rw [rights]
    exact hasBit (i := 0) bit
  by_cases zero : keyWord s 68 0 = 0
  · obtain ⟨other, bit⟩ := delete_authority image fresh fork sel zero unique run
    exact managed other (manager bit)
  have allow := edit_permission image fresh fork sel run
  have inst := installed_eq image fresh fork sel zero sep run
  unfold Allowed at allow
  dsimp only at allow
  by_cases self : cdw s 4 = cdw s 36
  · rw [ite_eq_left self] at allow
    obtain ⟨bit, mask, account⟩ := allow
    refine rotation_permission self zero ?_ ?_
    · rw [rights]
      exact hasBit (i := 1) bit
    rw [inst, rights]
    show decodedRights (chainOf s) (keyWord s 68 160) (keyWord s 68 64) = _
    rw [mask, account]
  rw [ite_eq_right self] at allow
  rcases allow with bit | ⟨group, empty, tree, bits, scopeOK⟩
  · exact managed self (manager bit)
  obtain ⟨issue, tx⟩ := issueBits bits
  obtain ⟨_, r⟩ := edit_path image fresh fork sel zero run
  obtain ⟨_, _, valid⟩ := r.valid
  obtain ⟨form, account, height⟩ := one_time (chainOf s) valid tree
  have none := target_empty hash genesis ht dst stamps empty
  have grp : (actor s).group = (target s).group := group
  have issue' : k.rights.issueTree = true := by rw [rights]; exact issue
  have tx' : k.rights.tx = true := by rw [rights]; exact tx
  have allows : k.rights.scope.allows ⟨chainOf s, keyWord s 68 64⟩ = true := by
    rw [rights]
    rcases scopeOK with all | exactScope
    · simp [decodedRights, all, Scope.allows]
    · simp [decodedRights, ← exactScope, account.ne', Scope.allows]
  unfold Agile.row at none
  simp [Local.permission, changeRequest, grp, allowed, diff_id self grp, replacement, zero, none, canIssue,
    inst, form, issue', tx', allows, Credential.treeFor, payment, height]

/-- A valid one-time key has only the payment right. Every branch of a permitted edit needs a
management, rotation or issuance right. -/
theorem issuer_reusable (valid : k.valid = true)
    (permit : Local.permission k (changeRequest s d m g) = true) :
    Agile.kind (scheme k.key) = false := by
  obtain ⟨key, r⟩ := k
  cases key with
  | reusable => rfl
  | wots =>
    cases hs : r.scope <;> simp [Credential.valid, hs, Credential.treeFor] at valid
    obtain ⟨_, rights⟩ := valid
    subst r
    simp only [Local.permission, changeRequest] at permit
    by_cases other : (actor s).group ≠ (target s).group
    · simp [other, payment] at permit
    simp only [ite_eq_right other, allowed] at permit
    by_cases self : (actor s).id = (target s).id
    · cases h : replacement s d <;> simp [self, h, payment] at permit
    simp only [ite_eq_right self, payment, Bool.false_or] at permit
    exact (Bool.false_ne_true (limited_issue permit).2.2.1).elim

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delete_present
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_permission_model
#print axioms Blanc.Lift.FlatSafeOwner.Edit.issuer_reusable
