import Flat.Authority

namespace Flat

variable {w : World} {o : Nat} {d : Bool} {s t : State} {c : Call} {q : Query}

/-- WOTS validation is restricted to transaction credentials for the exact
account, with a leaf index in the specified nonce range. -/
theorem wots_counts {g verifier root start height : Nat} {r : Rights}
    (hs : Inv s) (h : counts w o s q = true)
    (ht : s.atId q.id = some ⟨⟨.wots verifier root start height, r⟩, g⟩) :
    r = payment q.account ∧ q.gen = g ∧ height > 0 ∧
    ∃ n k, q.purpose = .tx n k ∧ start ≤ n ∧ n - start < 2 ^ (height - 1) ∧
      w.wots verifier root o q.id g q.account start height ((n - start) * 2 + k.val) q.hash q.sig = true := by
  obtain ⟨e, he, hg, hp, hc⟩ := counts_only h
  have hv := hs.valid _ _ ht
  rw [ht] at he
  cases Option.some.inj he
  cases hscope : r.scope <;> simp [Credential.valid, hscope, Credential.treeFor] at hv
  obtain ⟨hh, hr⟩ := hv
  cases hq : q.purpose <;> simp [check, hq] at hc
  simp [permits, hr, hq, payment, Scope.allows] at hp
  change q.gen = g at hg
  rw [hg] at hc
  exact ⟨by rw [hr, hp], hg, hh, _, _, rfl, hc.1.1, hc.1.2, hc.2⟩

theorem index_unique {start n m : Nat} {k l : Fin 2} (hn : start ≤ n) (hm : start ≤ m)
    (h : (n - start) * 2 + k.val = (m - start) * 2 + l.val) :
    n = m ∧ k = l := by
  omega

/-- Revoking a registration immediately disables every query against that row. -/
theorem revoked (hs : step w o d s c = some t) (ht : c.op.target = q.id)
    (hr : c.op.after = none) : counts w o t q = false := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := authorized hs
  simp [counts, write, ht, hr]

/-- Every query to a distinct row keeps its verdict. This applies even to
a WOTS root registered by the credential being removed. -/
theorem independent (hs : step w o d s c = some t) (hne : q.id ≠ c.op.target) :
    counts w o t q = counts w o s q := by
  simp only [counts, unchanged hs hne]

end Flat
