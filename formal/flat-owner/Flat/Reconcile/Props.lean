import Flat.Reconcile.Model

namespace Flat.Reconcile
variable {o n m : Nat} {s t u v : State} {w w' : Rules} {c d : Consent}
  {domain : Plan} {p : Local.Packet}

/-- Exact local authority, successor possession, and the agreed destination
are all necessary. There is no condition on the other chain's delivery. -/
theorem authorized (h : reset w o n s c = some t) :
    c.owner = o ∧ c.chain = n ∧ c.prior = s.era ∧ c.expected = s.book c.group ∧
    s.era.height < c.next.height ∧ t = clean c.next ∧
    w.signed c.next.key .accept c = true ∧
    ∃ a stamp, (s.book c.group).get c.id = some (a, stamp) ∧
      a.rights.canRelease = true ∧ a.key ≠ c.next.key ∧ w.signed a.key .release c = true := by
  unfold reset at h
  split at h
  · rename_i ok
    unfold ready at ok
    split at ok
    · contradiction
    · rename_i a stamp he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨ho, hn, hp, hg, hh, hk⟩, hm⟩, hr⟩, ha⟩ := ok
      exact ⟨ho, hn, hp, hg, hh, (Option.some.inj h).symm, ha, a, stamp, he, hm, hk, hr⟩
  · contradiction

/-- Sufficient conditions for recovery. A relayer can use the signatures
without the signers being online at the same time. -/
theorem install {a : Credential} {stamp : Local.Group}
    (ho : c.owner = o) (hn : c.chain = n) (hp : c.prior = s.era)
    (hg : c.expected = s.book c.group) (hh : s.era.height < c.next.height)
    (he : (s.book c.group).get c.id = some (a, stamp))
    (hm : a.rights.canRelease = true) (hk : a.key ≠ c.next.key)
    (hr : w.signed a.key .release c = true) (ha : w.signed c.next.key .accept c = true) :
    reset w o n s c = some (clean c.next) := by
  simp [reset, ready, he, ho, hn, hp, hg, hh, hm, hk, hr, ha]

theorem local_consent (h : reset w o n s c = some t) (hne : n ≠ m) :
    reset w' o m u c = none := by
  cases hx : reset w' o m u c with
  | none => rfl
  | some _ => exact False.elim (hne ((authorized h).2.1.symm.trans (authorized hx).2.1))

/-- Different manager keys, group histories and prior reset heights are
allowed. Equality is of the complete resulting state, not just its key. -/
theorem converge (hl : reset w o n s c = some t) (hr : reset w' o m u d = some v)
    (same : c.next = d.next) : t = v := by
  rw [(authorized hl).2.2.2.2.2.1, (authorized hr).2.2.2.2.2.1, same]

theorem clean_has_manager (plan : Plan) : Local.Manager (clean plan).book :=
  Local.initial ..

theorem sole_registration {plan : Plan} {g i : Nat} {a : Credential} {stamp : Local.Group}
    (h : ((clean plan).book g).get i = some (a, stamp)) :
    g = plan.group ∧ i = plan.id ∧ a.key = plan.key ∧ a.rights.manage = true := by
  by_cases hg : g = plan.group
  · by_cases hi : i = plan.id
    · simp [clean, Local.bootstrap, Local.Group.get, Local.Group.put, Local.lookup, hg, hi] at h
      rw [← h.1]
      exact ⟨hg, hi, rfl, rfl⟩
    · simp [clean, Local.bootstrap, Local.Group.get, Local.Group.put, Local.lookup, hg, hi] at h
  · simp [clean, Local.bootstrap, Local.Group.get, Local.lookup, hg] at h

theorem edit_ok (h : edit w o s domain p = some t) :
    s.era = domain ∧ t.era = s.era ∧
    Local.applyPacket (w.ordinary domain) o s.book p = some t.book := by
  unfold edit at h
  split at h
  · rename_i he
    cases hx : Local.applyPacket (w.ordinary domain) o s.book p <;> simp [hx] at h
    subst t
    exact ⟨he.symm, he, rfl⟩
  · contradiction

theorem manager_survives (hm : Local.Manager s.book) (h : Run o n s t) :
    Local.Manager t.book := by
  induction h with
  | refl => exact hm
  | change _ he ih => exact Local.manager_step ih (edit_ok he).2.2
  | reconcile _ hr _ => rw [(authorized hr).2.2.2.2.2.1]; exact clean_has_manager _

theorem monotone (h : Run o n s t) : s.era.height ≤ t.era.height := by
  induction h with
  | refl => exact Nat.le_refl _
  | change _ he ih => rw [(edit_ok he).2.1]; exact ih
  | reconcile _ hr ih =>
    rw [(authorized hr).2.2.2.2.2.1]
    exact Nat.le_trans ih (Nat.le_of_lt (authorized hr).2.2.2.2.1)

theorem retired (h : reset w o n s c = some t) (future : Run o n t u)
    (old : domain.height ≤ s.era.height) : domain ≠ u.era := by
  have ht := monotone future
  rw [(authorized h).2.2.2.2.2.1] at ht
  exact fun eq => (Nat.not_lt_of_ge old) (eq.symm ▸
    Nat.lt_of_lt_of_le (authorized h).2.2.2.2.1 ht)

theorem stale_edit (h : reset w o n s c = some t) (future : Run o n t u)
    (old : domain.height ≤ s.era.height) (packet : Local.Packet) :
    edit w' o u domain packet = none := by
  simp [edit, retired h future old]

theorem stale_reset (h : reset w o n s c = some t) (future : Run o n t u)
    (old : d.prior.height ≤ s.era.height) : reset w' o n u d = none := by
  cases hd : reset w' o n u d with
  | none => rfl
  | some _ => exact False.elim (retired h future old (authorized hd).2.2.1)

theorem stale_signature (h : reset w o n s c = some t) (future : Run o n t u)
    (old : domain.height ≤ s.era.height) (g : Nat) (stamp : Local.Group) (q : Query) :
    accepts w' o n u domain g stamp q = false := by
  simp [accepts, retired h future old]

/-- Every common sequence of ordinary operations produces identical
results, including identical rejections, given the same verification facts.
Account signatures remain chain-specific. -/
def follow (w : Rules) (o : Nat) (s : State) (ps : List (Plan × Local.Packet)) :=
  ps.foldlM (fun x p => edit w o x p.1 p.2) s

theorem continue_together (hl : reset w o n s c = some t) (hr : reset w' o m u d = some v)
    (same : c.next = d.next) (rules : Rules) (ps : List (Plan × Local.Packet)) :
    follow rules o t ps = follow rules o v ps := by
  rw [converge hl hr same]

end Flat.Reconcile
