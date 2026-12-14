import Flat.Local.Model

namespace Flat.Local
variable {w : Rules} {o : Nat} {b t u : Book} {p q : Packet} {g : Nat}

theorem applied (h : applyPacket w o b p = some t) :
    ok w o b p = true ∧ t = commit b p.req := by
  unfold applyPacket at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · contradiction

theorem authorized (h : applyPacket w o b p = some t) :
    ∃ k, issuer b p.req = some (k, p.req.registration) ∧
      expectedState (b p.req.target) p.req.op = true ∧ permission k p.req = true ∧
      wellFormed w o p = true ∧ w.authorize k.key o p.req p.sig = true := by
  have ha := (applied h).1
  unfold ok at ha
  split at ha
  · contradiction
  · rename_i k stamp he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨⟨rfl, hm⟩, hp⟩, hw⟩, hv⟩ := ha
    exact ⟨k, he, hm, hp, hw, hv⟩

theorem unchanged (h : applyPacket w o b p = some t) (hn : g ≠ p.req.target) :
    t g = b g := by simp [(applied h).2, commit, hn]

theorem written (h : applyPacket w o b p = some t) :
    t p.req.target = result p.req.op := by simp [(applied h).2, commit]

/-- Any two successful applications of one packet produce identical target
groups, even when the prior writes of a retired group differed. -/
theorem converge {b' : Book} (h : applyPacket w o b p = some t)
    (h' : applyPacket w o b' p = some u) : t p.req.target = u p.req.target :=
  (written h).trans (written h').symm

theorem exact_prior {expected : Group} {i : Nat} {k : Option Credential}
    (h : applyPacket w o b p = some t) (hop : p.req.op = .set expected i k) :
    b p.req.target = expected := by
  obtain ⟨_, _, he, _⟩ := authorized h
  simpa [hop, expectedState] using he

/-- Only the issuer registration and target precondition need agree.
Other edits to the issuer's group may have left its registration intact. -/
theorem replay (h : applyPacket w o b p = some t)
    (ha : issuer u p.req = issuer b p.req)
    (he : expectedState (u p.req.target) p.req.op = true) :
    applyPacket w o u p = some (commit u p.req) := by
  obtain ⟨k, hi, _, hp, hw, hv⟩ := authorized h
  simp [applyPacket, ok, ha, hi, he, hp, hw, hv]

theorem replay_retirement {n : Nat}
    (h : applyPacket w o b p = some t) (hop : p.req.op = .retire n)
    (ha : issuer u p.req = issuer b p.req)
    (he : (u p.req.target).epoch = n) :
    applyPacket w o u p = some (commit u p.req) :=
  replay h ha (by simp [hop, expectedState, he])

/-- A common replacement signed against the cleared group now works on
both networks. No hypothesis about the pre-retirement write counts. -/
theorem replace_after_retirement {n : Nat} {b' x : Book}
    (h : applyPacket w o b p = some t) (h' : applyPacket w o b' p = some u)
    (_ : p.req.op = .retire n) (hq : applyPacket w o t q = some x)
    (ht : q.req.target = p.req.target) (ha : issuer u q.req = issuer t q.req) :
    applyPacket w o u q = some (commit u q.req) ∧
      x q.req.target = (commit u q.req) q.req.target := by
  obtain ⟨_, _, he, _⟩ := authorized hq
  have same : u q.req.target = t q.req.target := ht ▸ (converge h' h)
  have ok' := replay hq ha (by rw [same]; exact he)
  exact ⟨ok', converge hq ok'⟩

/-- Neither operation writes the other's target or the other's issuer. -/
structure Independent (p q : Packet) : Prop where
  targets : p.req.target ≠ q.req.target
  first : p.req.source ≠ q.req.target
  second : q.req.source ≠ p.req.target

theorem commute (h : applyPacket w o b p = some t) (h' : applyPacket w o b q = some u)
    (hi : Independent p q) :
    ∃ x, applyPacket w o t q = some x ∧ applyPacket w o u p = some x := by
  obtain ⟨_, _, he, _⟩ := authorized h
  obtain ⟨_, _, he', _⟩ := authorized h'
  have left := replay (u := t) h'
    (by unfold issuer; rw [unchanged h hi.second])
    (by rw [unchanged h hi.targets.symm]; exact he')
  have right := replay (u := u) h
    (by unfold issuer; rw [unchanged h' hi.first])
    (by rw [unchanged h' hi.targets]; exact he)
  refine ⟨_, left, ?_⟩
  rw [right]
  congr 1
  funext i
  rw [(applied h).2, (applied h').2]
  by_cases hip : i = p.req.target
  · simp [commit, hip, hi.targets]
  · simp [commit, hip]

theorem epoch_mono (h : Run w o b t) (j : Nat) : (b j).epoch ≤ (t j).epoch := by
  induction h with
  | refl => exact Nat.le_refl _
  | next p _ hs ih =>
    by_cases hj : j = p.req.target
    · subst j
      obtain ⟨_, _, he, _⟩ := authorized hs
      rw [written hs]
      cases hop : p.req.op <;> simp [hop, expectedState] at he
      · simpa [result, Group.put, ← he] using ih
      · simp only [result]; omega
    · rw [unchanged hs hj]; exact ih

theorem retired {n : Nat} (h : applyPacket w o b p = some t)
    (hop : p.req.op = .retire n) (f : Run w o t u) :
    n < (u p.req.target).epoch := by
  have he := epoch_mono f p.req.target
  rw [written h, hop] at he
  exact he

theorem stale_approval {n chain : Nat} {stamp : Group} (h : applyPacket w o b p = some t)
    (hop : p.req.op = .retire n) (f : Run w o t u) (hs : stamp.epoch ≤ n) (a : Query) :
    accepts w o chain u p.req.target stamp a = false := by
  have hn := Nat.ne_of_lt (Nat.lt_of_le_of_lt hs (retired h hop f))
  unfold accepts
  split <;> simp [hn]

theorem stale_write {n : Nat} {prior : Group} {i : Nat} {k : Option Credential}
    (h : applyPacket w o b p = some t) (hop : p.req.op = .retire n)
    (f : Run w o t u) (ht : q.req.target = p.req.target)
    (hq : q.req.op = .set prior i k) (hs : prior.epoch ≤ n) :
    applyPacket w o u q = none := by
  cases he : applyPacket w o u q with
  | none => rfl
  | some _ =>
    have bad := retired h hop f
    rw [← ht, exact_prior he hq] at bad
    exact False.elim (Nat.not_lt_of_ge hs bad)

end Flat.Local
