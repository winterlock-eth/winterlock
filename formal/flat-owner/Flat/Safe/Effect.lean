import Flat.Safe.Leaf

/-! Plug the three-slot Owner model into Safe's ordinary execution path.
Each comparison fixes Safe state, candidate transaction, votes and other
verification facts. A different committed transaction may change later state. -/
namespace Flat.Safe.Effect
open Leaf

/-- The selected owner decodes its signature as a transaction vote.
The query row is the zero-based slot in Owner.Model. Other owners keep
their own validation rules. The Safe supplies the signed transaction. -/
def plug (w : Owner.World) (e : Owner.Env) (s : Owner.State) (base : Rules) : Rules :=
  { base with verify := fun t v =>
      if v.owner = e.owner then
        match v.query.purpose with
        | .msg => false
        | .tx n choice =>
          if i : v.query.id < 3 then
            decide (e.chain = t.account.chain ∧ v.query.account = t.account ∧
              n = t.nonce ∧ v.query.hash = base.digest t) &&
            Owner.txCounts w e s t.account.safe ⟨v.query.id,i⟩ choice ⟨t.nonce,t.body⟩ v.query.sig
          else false
      else base.verify t v }

variable {w : Owner.World} {e : Owner.Env} {s : Owner.State} {b : Rules}
  {k : Id} {t : Tx} {v : Vote} {a : Attempt} {n m : Nat}

theorem changed_vote (h : (plug (expose w k) e s b).verify t v ≠ (plug w e s b).verify t v) :
    v.owner = k.owner ∧ t.account = ⟨k.chain,k.safe⟩ ∧ t.nonce = k.nonce := by
  by_cases ho : v.owner = e.owner
  · cases hp : v.query.purpose with
    | msg => simp [plug,ho,hp] at h
    | tx nonce choice =>
      by_cases hi : v.query.id < 3
      · have conditions : e.chain = t.account.chain ∧ v.query.account = t.account ∧
            nonce = t.nonce ∧ v.query.hash = b.digest t := by
          apply Classical.byContradiction
          intro no
          simp only [plug,ho,hp,hi,ite_true,dite_eq_left,decide_eq_false no,Bool.false_and] at h
          exact h rfl
        simp [plug,ho,hp,hi,conditions] at h
        have sc := confined h
        have hc := conditions.1.symm.trans sc.chain
        exact ⟨ho.trans sc.owner,by rw [← hc,← sc.account],sc.nonce⟩
      · simp [plug,ho,hp,hi] at h
  · simp [plug,ho] at h

/-- If the outcome changes there is a specific required vote whose
verification changed. Trailing signature data plays no role. -/
theorem witness (h : commits (plug (expose w k) e s b) n a ≠ commits (plug w e s b) n a) :
    ∃ v ∈ a.votes.take b.threshold,
      (plug (expose w k) e s b).verify a.tx v ≠ (plug w e s b).verify a.tx v := by
  apply Classical.byContradiction
  intro no
  have eq : ∀ v ∈ a.votes.take b.threshold,
      (plug (expose w k) e s b).verify a.tx v = (plug w e s b).verify a.tx v := by
    intro v hv
    exact Classical.byContradiction fun diff => no ⟨v,hv,diff⟩
  apply h
  have all : (a.votes.take b.threshold).all (fun v =>
      b.owners.contains v.owner && (plug (expose w k) e s b).verify a.tx v) =
      (a.votes.take b.threshold).all (fun v =>
      b.owners.contains v.owner && (plug w e s b).verify a.tx v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h v hv => by rw [← eq v hv]; exact h v hv,
           fun h v hv => by rw [eq v hv]; exact h v hv⟩
  unfold commits check
  change (decide _ && (decide _ && (a.votes.take b.threshold).all
    (fun v => b.owners.contains v.owner && (plug (expose w k) e s b).verify a.tx v)) &&
    a.otherChecks && _) = _
  rw [all]
  rfl

theorem single_nonce (h : commits (plug (expose w k) e s b) n a ≠ commits (plug w e s b) n a) :
    a.tx.account = ⟨k.chain,k.safe⟩ ∧ n = k.nonce ∧ a.tx.nonce = n := by
  obtain ⟨v,_,diff⟩ := witness h
  obtain ⟨_,account,nonce⟩ := changed_vote diff
  by_cases same : a.tx.nonce = n
  · exact ⟨account,same.symm.trans nonce,same⟩
  · simp [commits,same] at h

theorem expired (past : k.nonce < n) (run : Run ⟨k.chain,k.safe⟩ n m) :
    commits (plug (expose w k) e s b) m a = commits (plug w e s b) m a := by
  apply Classical.byContradiction
  intro h
  have conflict := (single_nonce h).2.1
  have le := monotone run
  omega

/-- Even an arbitrary signature at the affected leaf accounts for at most
one owner. Each other required vote still passes its original verifier. -/
theorem other_votes (yes : commits (plug (expose w k) e s b) n a = true) :
    ((a.votes.take b.threshold).map Vote.owner).Nodup ∧
    (a.votes.take b.threshold).length = b.threshold ∧
    ∀ v ∈ a.votes.take b.threshold, v.owner ≠ k.owner →
      b.owners.contains v.owner = true ∧ (plug w e s b).verify a.tx v = true := by
  have hc := (committed yes).2.1
  refine ⟨once_per_owner (w := plug (expose w k) e s b) hc,?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  refine ⟨hc.1.2.2.1,?_⟩
  intro v hv other
  have eq : (plug (expose w k) e s b).verify a.tx v = (plug w e s b).verify a.tx v :=
    Classical.byContradiction fun h => other (changed_vote h).1
  rw [← eq]
  exact hc.2 v hv

end Flat.Safe.Effect
