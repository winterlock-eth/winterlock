import Flat.Policy.Model

namespace Flat.Policy
variable {o n t g i : Nat} {s u : Ledger} {facts : Recovery.Evidence}
  {w : Reconcile.Rules} {era : Reconcile.Plan} {p : Local.Packet}
  {c : Reconcile.Consent} {account : Account} {policy : Policy}

theorem recovered (h : recover o n t s = some u) :
    Recovery.finish o n t s.current = some u.current ∧
    ∃ x, Recovery.active o n s.current = some x ∧
      u.paths = singleton x.ticket.next
        (extend s x.ticket.group x.ticket.row .recovery [(.claim, scheme x.ticket.next.key)]) := by
  cases hf : Recovery.finish o n t s.current <;> cases ha : Recovery.active o n s.current <;>
    simp [recover, hf, ha] at h
  subst u
  exact ⟨rfl, _, rfl, rfl⟩

/-- Adding the observer cannot create an execution absent from the model. -/
theorem projects (h : Trace o n facts t s) : Recovery.Trace facts o n t s.current := by
  induction h with
  | genesis _ plan => exact .initial _ _ (Reconcile.clean_has_manager plan)
  | wait _ ht ih => exact .wait ih ht
  | update _ he ih =>
    obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    exact .update ih hx
  | direct _ he ih =>
    obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    exact .direct ih hx
  | request _ he ih =>
    obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    exact .propose ih hx
  | complete _ he ih => exact .complete ih (recovered he).1

def Known (s : Ledger) := ∀ j row k stamp,
  (s.current.base.book j).get row = some (k, stamp) → ∃ xs, s.paths j row = some xs

theorem extended {k : Credential} {stamp : Local.Group} (h : Known s)
    (hr : (s.current.base.book g).get i = some (k, stamp)) (role : Use) (extra : Path) :
    ∃ xs, extend s g i role extra = some xs := by
  obtain ⟨ys, hy⟩ := h _ _ _ _ hr
  simp [extend, hr, hy]

theorem clean_known {plan : Reconcile.Plan} {xs : Path}
    (hc : s.current.base = Reconcile.clean plan)
    (hp : s.paths = singleton plan (some xs)) : Known s := by
  intro j row k stamp hr
  rw [hc] at hr
  obtain ⟨hg, hi, _⟩ := Reconcile.sole_registration hr
  exact ⟨xs, by simp [hp, singleton, hg, hi]⟩

theorem known_change (hk : Known s) (h : change w o s era p = some u) : Known u := by
  obtain ⟨new, he, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp he
  have hs := (Reconcile.edit_ok hx).2.2
  obtain ⟨issuer, hi, _⟩ := Local.authorized hs
  intro g i k stamp hr
  change (x.book g).get i = some (k, stamp) at hr
  change ∃ xs, revised s p.req g i = some xs
  by_cases hg : g = p.req.target
  · subst g
    rw [Local.written hs] at hr
    cases hop : p.req.op with
    | retire _ => rw [hop] at hr; contradiction
    | set old row next =>
      rw [hop] at hr
      by_cases hi' : i = row
      · subst i
        cases hn : next with
        | none =>
          simp [Local.result, Local.Group.put, Local.Group.get, Local.lookup, hn] at hr
        | some a =>
          simpa [revised, hop, hn] using extended hk hi .grant (possession a)
      · rw [← Local.exact_prior hs hop] at hr
        simp only [Local.result, Local.get_other _ _ hi'] at hr
        simpa [revised, hop, hi'] using hk _ _ _ _ hr
  · rw [Local.unchanged hs hg] at hr
    simpa [revised, hg] using hk _ _ _ _ hr

/-- For every live row in a verified history the observer has a path.
A sibling update and a timer start do not erase it. -/
theorem known (h : Trace o n facts t s) : Known s := by
  induction h with
  | genesis _ plan => exact clean_known (plan := plan) rfl rfl
  | wait _ _ ih => exact ih
  | update _ he ih => exact known_change ih he
  | @direct _ s u w c _ he ih =>
    obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨_, hr, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨_, _, _, _, _, rfl, _, _, _, ha, _⟩ := Reconcile.authorized hr
    obtain ⟨xs, hs⟩ := extended ih ha .release [(.acceptance, scheme c.next.key)]
    exact clean_known (plan := c.next) (xs := xs) rfl (congrArg (singleton c.next) hs)
  | request _ he ih =>
    obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨_, _, _, _, _, rfl⟩ := Recovery.started hx
    exact ih
  | complete _ he ih =>
    obtain ⟨hf, x, ha, hp⟩ := recovered he
    obtain ⟨_, hl⟩ := Recovery.active_iff.mp ha
    obtain ⟨_, _, _, _, _, _, hr, _⟩ := Recovery.authority hl
    obtain ⟨ys, hy⟩ := extended ih hr .recovery [(.claim, scheme x.ticket.next.key)]
    rw [hy] at hp
    obtain ⟨y, ha', _, ht⟩ := Recovery.finish_iff.mp hf
    rw [ha] at ha'
    cases Option.some.inj ha'
    exact clean_known (by rw [ht]; rfl) hp

theorem accepted {q : Query} {stamp : Local.Group}
    (h : accepts policy w o account s era g stamp q = true) :
    q.account = account ∧ Reconcile.accepts w o account.chain s.current.base era g stamp q = true ∧
    ∃ k registration history,
      (s.current.base.book g).get q.id = some (k, registration) ∧
      s.paths g q.id = some history ∧
      policy account (purpose q.purpose, scheme k.key) = true ∧
      ∀ fact ∈ history, policy account fact = true := by
  unfold accepts at h
  split at h
  · rename_i k reg history hr hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, k, reg, history, hr, hp, h.1.2, h.2⟩
  · contradiction

/-- Exposing just a trusted leaf cannot erase the issuer's scheme or
any fact inherited from earlier issuers. -/
theorem inherits {role : Use} {extra xs : Path}
    (hx : extend s g i role extra = some xs) (hp : xs.all (policy account) = true) :
    ∃ a stamp old, (s.current.base.book g).get i = some (a, stamp) ∧
      s.paths g i = some old ∧ policy account (role, scheme a.key) = true ∧
      extra.all (policy account) = true ∧ old.all (policy account) = true := by
  cases hr : (s.current.base.book g).get i <;> cases he : s.paths g i <;>
    simp [extend, hr, he] at hx
  subst xs
  rename_i pair old
  rcases pair with ⟨a, reg⟩
  simpa [hr, he, List.all_append] using hp

end Flat.Policy
