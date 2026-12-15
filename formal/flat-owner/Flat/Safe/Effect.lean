import Flat.Safe.Leaf

/-! Plug the flat owner into Safe's ordinary execution path. Each comparison
fixes Safe state, candidate transaction, votes and other verification facts.
A different committed transaction may change later state. -/
namespace Flat.Safe.Effect
open Leaf

/-- The selected owner looks up the current era. The Safe supplies the
account, signed nonce and digest. Other owners keep their own checks. -/
def plug (e : Agile.Env) (d : Agile.Domain) (s : Agile.State) (b : Rules) : Rules :=
  { b with verify := fun t v =>
      if v.owner = d.owner then
        Agile.base e d s ⟨t.account,some t.nonce,b.digest t⟩
            ⟨s.ledger.current.base.era,v.group,v.stamp,v.query⟩
      else b.verify t v }

variable {e : Agile.Env} {d : Agile.Domain} {s : Agile.State} {b : Rules}
  {k : Id} {t : Tx} {v : Vote} {a : Attempt} {n m : Nat}

theorem changed_vote (h : (plug (expose e k) d s b).verify t v ≠ (plug e d s b).verify t v) :
    v.owner = k.domain.owner ∧ t.account = k.account ∧ t.nonce = k.nonce := by
  by_cases ho : v.owner = d.owner
  · simp only [plug,ho,ite_true] at h
    have sc := confined h
    exact ⟨ho.trans (congrArg Agile.Domain.owner sc.domain),sc.account,Option.some.inj sc.nonce⟩
  · simp [plug,ho] at h

/-- If the outcome changes there is a specific required vote whose
verification changed. Trailing signature data plays no role. -/
theorem witness (h : commits (plug (expose e k) d s b) n a ≠ commits (plug e d s b) n a) :
    ∃ v ∈ a.votes.take b.threshold,
      (plug (expose e k) d s b).verify a.tx v ≠ (plug e d s b).verify a.tx v := by
  apply Classical.byContradiction
  intro no
  have eq : ∀ v ∈ a.votes.take b.threshold,
      (plug (expose e k) d s b).verify a.tx v = (plug e d s b).verify a.tx v := by
    intro v hv
    exact Classical.byContradiction fun diff => no ⟨v,hv,diff⟩
  apply h
  have all : (a.votes.take b.threshold).all (fun v =>
      b.owners.contains v.owner && (plug (expose e k) d s b).verify a.tx v) =
      (a.votes.take b.threshold).all (fun v =>
      b.owners.contains v.owner && (plug e d s b).verify a.tx v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h v hv => by rw [← eq v hv]; exact h v hv,
           fun h v hv => by rw [eq v hv]; exact h v hv⟩
  unfold commits check
  change (decide _ && (decide _ && (a.votes.take b.threshold).all
    (fun v => b.owners.contains v.owner && (plug (expose e k) d s b).verify a.tx v)) &&
    a.otherChecks && _) = _
  rw [all]
  rfl

theorem single_nonce (h : commits (plug (expose e k) d s b) n a ≠ commits (plug e d s b) n a) :
    a.tx.account = k.account ∧ n = k.nonce ∧ a.tx.nonce = n := by
  obtain ⟨v,_,diff⟩ := witness h
  obtain ⟨_,account,nonce⟩ := changed_vote diff
  by_cases same : a.tx.nonce = n
  · exact ⟨account,same.symm.trans nonce,same⟩
  · simp [commits,same] at h

theorem expired (past : k.nonce < n) (run : Run k.account n m) :
    commits (plug (expose e k) d s b) m a = commits (plug e d s b) m a := by
  apply Classical.byContradiction
  intro h
  have conflict := (single_nonce h).2.1
  have le := monotone run
  omega

/-- Even an arbitrary signature at the affected leaf accounts for at most
one owner. Each other required vote still passes its original verifier. -/
theorem other_votes (yes : commits (plug (expose e k) d s b) n a = true) :
    ((a.votes.take b.threshold).map Vote.owner).Nodup ∧
    (a.votes.take b.threshold).length = b.threshold ∧
    ∀ v ∈ a.votes.take b.threshold, v.owner ≠ k.domain.owner →
      b.owners.contains v.owner = true ∧ (plug e d s b).verify a.tx v = true := by
  have hc := (committed yes).2.1
  refine ⟨once_per_owner (w := plug (expose e k) d s b) hc,?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  refine ⟨hc.1.2.2.1,?_⟩
  intro v hv other
  have eq : (plug (expose e k) d s b).verify a.tx v = (plug e d s b).verify a.tx v :=
    Classical.byContradiction fun h => other (changed_vote h).1
  rw [← eq]
  exact hc.2 v hv

end Flat.Safe.Effect
