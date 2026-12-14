import Flat.Recovery.Model

namespace Flat.Recovery
variable {o n now later : Nat} {s t : State} {r : Ticket} {w : Evidence} {p : Pending}
  {a : Reconcile.State} {k : Key}

theorem authority (h : live o n a r = some k) :
    r.owner = o ∧ r.chain = n ∧ r.prior = a.era ∧ a.era.height < r.next.height ∧
    k ≠ r.next.key ∧ ∃ x, (a.book r.group).get r.row = some (x, r.stamp) ∧
      x.rights.manage = true ∧ k = x.key := by
  unfold live at h
  split at h
  · contradiction
  · rename_i x reg hx
    split at h
    · rename_i ok
      obtain ⟨ho, hn, hp, rfl, hm, hk, hh⟩ := ok
      cases Option.some.inj h
      exact ⟨ho, hn, hp, hh, hk, x, hx, hm, rfl⟩
    · contradiction

theorem started (h : start w o n now s r = some t) :
    active o n s = none ∧ ∃ key, live o n s.base r = some key ∧
    w key .grant r = true ∧ w r.next.key .claim r = true ∧
    t = ⟨s.base, some ⟨r, key, now⟩⟩ := by
  unfold start at h
  split at h
  · rename_i key ha hl
    split at h
    · rename_i ok
      exact ⟨ha, key, hl, (Bool.and_eq_true _ _).mp ok |>.1,
        (Bool.and_eq_true _ _).mp ok |>.2, (Option.some.inj h).symm⟩
    · contradiction
  · contradiction

theorem active_iff :
    active o n s = some p ↔ s.pending = some p ∧ live o n s.base p.ticket = some p.key := by
  cases h : s.pending with
  | none => simp [active, h]
  | some x =>
    by_cases he : live o n s.base x.ticket = some x.key
    · simp [active, h, Option.filter, he]
      intro hxp
      subst p
      exact he
    · simp [active, h, Option.filter, he]
      intro hxp
      subst p
      exact he

theorem finish_iff :
    finish o n now s = some t ↔
      ∃ x, active o n s = some x ∧ x.due ≤ now ∧ t = idle (Reconcile.clean x.ticket.next) := by
  cases ha : active o n s with
  | none => simp [finish, ha]
  | some x =>
    by_cases hh : x.due ≤ now <;> simp [finish, ha, hh, eq_comm]

theorem recorded (tr : Trace w o n now s) (hp : s.pending = some p) :
    p.submitted ≤ now ∧ w p.key .grant p.ticket = true ∧ w p.ticket.next.key .claim p.ticket = true := by
  induction tr with
  | initial => contradiction
  | wait _ h ih => exact ⟨Nat.le_trans (ih hp).1 h, (ih hp).2⟩
  | propose _ hs _ =>
    obtain ⟨_, _, _, hg, hc, rfl⟩ := started hs
    cases Option.some.inj hp
    exact ⟨Nat.le_refl _, hg, hc⟩
  | update _ he ih =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ih hp
  | direct _ hr _ =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
    contradiction
  | complete _ hf _ =>
    obtain ⟨_, _, _, rfl⟩ := finish_iff.mp hf
    contradiction

/-- Every delayed installation uses a manager still authorized on the
executing chain, the exact approved successor, and both recorded signatures. -/
theorem finalized (tr : Trace w o n now s) (hf : finish o n now s = some t) :
    ∃ x, s.pending = some x ∧ live o n s.base x.ticket = some x.key ∧
      w x.key .grant x.ticket = true ∧ w x.ticket.next.key .claim x.ticket = true ∧
      x.submitted + x.ticket.extraWait < now ∧
      t = idle (Reconcile.clean x.ticket.next) ∧ s.base.era.height < t.base.era.height := by
  obtain ⟨x, ha, hh, rfl⟩ := finish_iff.mp hf
  obtain ⟨hp, hl⟩ := active_iff.mp ha
  obtain ⟨_, hg, hc⟩ := recorded tr hp
  exact ⟨x, hp, hl, hg, hc, hh, rfl, (authority hl).2.2.2.1⟩

theorem pending_after_start (h : start w o n now s r = some t) :
    ∃ key, t.base = s.base ∧ active o n t = some ⟨r, key, now⟩ := by
  obtain ⟨_, key, hl, _, _, rfl⟩ := started h
  exact ⟨key, rfl, active_iff.mpr ⟨rfl, hl⟩⟩

theorem no_restart (h : active o n s = some p) (x : Ticket) :
    start w o n now s x = none := by simp [start, h]

theorem no_early_reset (h : start w o n now s r = some t)
    (early : later ≤ now + r.extraWait) : finish o n later t = none := by
  obtain ⟨key, _, ha⟩ := pending_after_start h
  simp [finish, ha, Pending.due, Nat.not_le_of_lt (Nat.lt_succ_of_le early)]

/-- Conditional progress. Anyone can submit finalization once the clock
has advanced far enough if the approval remains live. -/
theorem available (ha : active o n s = some p) (hh : p.due ≤ later) :
    finish o n later s = some (idle (Reconcile.clean p.ticket.next)) :=
  finish_iff.mpr ⟨p, ha, hh, rfl⟩

theorem manager_survives (h : Trace w o n now s) : Local.Manager s.base.book := by
  induction h with
  | initial _ _ hm => exact hm
  | wait _ _ ih => exact ih
  | propose _ hs ih =>
    obtain ⟨_, hb, _⟩ := pending_after_start hs
    rw [hb]
    exact ih
  | update _ he ih =>
    obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp he
    exact Local.manager_step ih (Reconcile.edit_ok ha).2.2
  | direct _ hr _ =>
    obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [(Reconcile.authorized ha).2.2.2.2.2.1]
    exact Reconcile.clean_has_manager _
  | complete _ hf _ =>
    obtain ⟨_, _, _, rfl⟩ := finish_iff.mp hf
    exact Reconcile.clean_has_manager _

end Flat.Recovery
