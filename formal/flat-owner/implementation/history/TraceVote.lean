import FlatV.TraceKeys

namespace Flat.Agile.Provenance
set_option autoImplicit false
open Policy
variable {E : Evidence} {d : Domain} {first era : Reconcile.Plan} {s : State} {e : Env}
  {r : Row} {k actor : Credential} {g : Local.Group} {p : Local.Packet}
  {v root start height : Nat} {rights : Rights} {a : Approval} {m : Demand}

private theorem payment_only {v root start height : Nat} {rights : Rights}
    (valid : Credential.valid ⟨.wots v root start height,rights⟩ = true) :
    ∃ account, rights = payment account := by
  cases hs : rights.scope <;> simp [Credential.valid,hs,Credential.treeFor] at valid
  exact ⟨_,valid.2⟩

/-- A one-time tree can never supply the authorization for an installation. -/
theorem Grant.reusable (hist : History E d first s) (h : Grant E d s era r k g actor p) :
    ∃ profile material, actor.key = .reusable profile material := by
  have valid := registered hist.run _ _ _ _ h.source
  have allowed := h.allowed
  cases actor with
  | mk key ar =>
    cases key with
    | reusable id pk => exact ⟨_,_,rfl⟩
    | wots id pk fromNonce depth =>
      obtain ⟨account,rfl⟩ := payment_only valid
      by_cases hg : p.req.source = p.req.target
      · by_cases hi : p.req.actor = r.id
        · simp [Local.permission,hg,h.op,Flat.allowed,hi,payment] at allowed
        simp [Local.permission,hg,h.op,Flat.allowed,hi,payment] at allowed
        obtain ⟨_,_,no,_⟩ := limited_issue allowed
        contradiction
      simp [Local.permission,hg,payment] at allowed

/-- The signer may since have been rotated, deleted or retired. Both its
registration and the destination group are those used at grant time. -/
def Enrolled (E : Evidence) (d : Domain) (first era : Reconcile.Plan)
    (r : Row) (k : Credential) (g : Local.Group) : Prop :=
  ∃ before actor p, History E d first before ∧ Grant E d before era r k g actor p ∧
    (∃ profile material, actor.key = .reusable profile material) ∧
    Origin E d first era (issuer p) actor p.req.registration

theorem wots_enrolled (hist : History E d first s)
    (found : row s r = some (⟨.wots v root start height,rights⟩,g)) :
    Enrolled E d first s.ledger.current.base.era r ⟨.wots v root start height,rights⟩ g := by
  generalize he : s.ledger.current.base.era = era
  have origin := keys_valid hist found
  rw [he] at origin
  cases origin with
  | grant past proof prior => exact ⟨_,_,_,past,proof,proof.reusable past,prior⟩

/-- The application supplies the demand. Its account, nonce and hash are
bound by the accepted approval. The historical signature on the tree and
the current leaf signature are two different checks. -/
theorem tx_valid (hist : History E d first s) (yes : base e d s m a = true)
    (found : row s ⟨a.group,a.q.id⟩ = some (⟨.wots v root start height,rights⟩,a.stamp)) :
    Enrolled E d first a.era ⟨a.group,a.q.id⟩ ⟨.wots v root start height,rights⟩ a.stamp ∧
    m.account.chain = d.chain ∧ rights = payment m.account ∧ height > 0 ∧
    ∃ n which, m.nonce = some n ∧ a.q.purpose = .tx n which ∧
      start ≤ n ∧ n - start < 2 ^ (height - 1) ∧ (n - start) * 2 + which.val < 2 ^ height ∧
      e.verify (.wots v root start height)
        (.leaf d a.era a.group a.stamp a.q.id a.q.gen m.account
          ((n - start) * 2 + which.val) m.hash) a.q.sig = true := by
  obtain ⟨chain,account,nonce,hash,era⟩ := binding yes
  have accepted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).2).2
  obtain ⟨pay,_,_,ht,n,which,purpose,low,high,check⟩ :=
    Local.one_time_scope (registered hist.run) accepted found
  rw [purpose] at nonce
  have bound : (n - start) * 2 + which.val < 2 ^ height := by
    rw [show height = height - 1 + 1 by omega,Nat.pow_succ]
    omega
  rw [← account,← hash]
  exact ⟨era.symm ▸ wots_enrolled hist found,by rwa [account],pay,ht,n,which,nonce.symm,purpose,
    low,high,bound,(Bool.and_eq_true_iff.mp check).2⟩

end Flat.Agile.Provenance
