import Flat.Recovery.Props

namespace Flat.Recovery
variable {o n now : Nat} {s t : State} {r : Ticket} {w : Evidence}
  {a b : Reconcile.State} {k : Key} {v : Reconcile.Rules}
  {domain : Reconcile.Plan} {p : Local.Packet}

/-- Explicitly overwrite or remove the authorizing manager row in its
existing group, using the ordinary edit rules. Even reusing the same key
creates a fresh registration. -/
def Touches (r : Ticket) (p : Local.Packet) : Prop :=
  p.req.target = r.group ∧ ∃ x next, p.req.op = .set x r.row next

/-- All future changes of the underlying book, including both ways to reset.
Time and proposals do not change it. -/
inductive Future (o n : Nat) : Reconcile.State → Reconcile.State → Prop where
  | refl (a : Reconcile.State) : Future o n a a
  | ordinary {a b c : Reconcile.State} {v : Reconcile.Rules} {domain : Reconcile.Plan} {p : Local.Packet} :
      Future o n a b → Reconcile.edit v o b domain p = some c → Future o n a c
  | direct {a b c : Reconcile.State} {v : Reconcile.Rules} {x : Reconcile.Consent} :
      Future o n a b → Reconcile.reset v o n b x = some c → Future o n a c
  | delayed {a : Reconcile.State} {b c : State} {now : Nat} :
      Future o n a b.base → finish o n now b = some c → Future o n a c.base

theorem stamp_bound {x stamp : Local.Group} {i : Nat} {cred : Credential}
    (h : x.get i = some (cred, stamp)) : stamp.writes.length ≤ x.writes.length := by
  rcases x with ⟨epoch, writes⟩
  simp only [Local.Group.get] at h
  induction writes with
  | nil => contradiction
  | cons pair rest ih =>
    rcases pair with ⟨j, c⟩
    by_cases he : i = j
    · cases c <;> simp [Local.lookup, he] at h
      rw [← h.2]; exact Nat.le_refl _
    · simp [Local.lookup, he] at h
      exact Nat.le_succ_of_le (ih h)

/-- The old registration is from an earlier era, an earlier group epoch,
or an earlier overwritten row in this epoch. -/
def Dead (r : Ticket) (s : Reconcile.State) : Prop :=
  r.prior.height < s.era.height ∨
    (r.prior = s.era ∧
     (r.stamp.epoch < (s.book r.group).epoch ∨
      (r.stamp.epoch = (s.book r.group).epoch ∧
       r.stamp.writes.length < (s.book r.group).writes.length ∧
       ∀ x, (s.book r.group).get r.row ≠ some (x, r.stamp))))

theorem after_veto (hl : live o n a r = some k)
    (he : Reconcile.edit v o a domain p = some b) (ht : Touches r p) : Dead r b := by
  obtain ⟨_, _, hp, _, _, cred, hr, _⟩ := authority hl
  obtain ⟨_, hb, hs⟩ := Reconcile.edit_ok he
  obtain ⟨hg, x, next, hx⟩ := ht
  have ha := Local.exact_prior hs hx
  have hw := Local.written hs
  rw [hg] at ha hw
  rw [ha] at hr
  rw [hx] at hw
  have hn := stamp_bound hr
  refine Or.inr ⟨hp.trans hb.symm, Or.inr ?_⟩
  rw [hw]
  refine ⟨Local.registration_epoch (x := x) hr, Nat.lt_succ_of_le hn, ?_⟩
  intro y hy
  cases next <;> simp [Local.result, Local.Group.put, Local.Group.get, Local.lookup] at hy
  have hh := congrArg (fun z : Local.Group => z.writes.length) hy.2
  simp at hh
  omega

theorem Dead.advance (h : Dead r a) (hh : a.era.height < b.era.height) : Dead r b := by
  left
  rcases h with hold | ⟨he, _⟩
  · exact Nat.lt_trans hold hh
  · rwa [he]

theorem Dead.edit (h : Dead r a) (he : Reconcile.edit v o a domain p = some b) : Dead r b := by
  obtain ⟨_, hb, hs⟩ := Reconcile.edit_ok he
  unfold Dead
  rw [hb]
  rcases h with hold | ⟨heq, hold⟩
  · exact Or.inl hold
  refine Or.inr ⟨heq, ?_⟩
  by_cases hg : r.group = p.req.target
  · rw [hg] at hold ⊢
    rw [Local.written hs]
    cases hop : p.req.op with
    | retire j =>
      obtain ⟨_, _, hm, _⟩ := Local.authorized hs
      simp [hop, Local.expectedState] at hm
      left
      simp only [Local.result]
      rcases hold with hlt | ⟨hepoch, _⟩ <;> omega
    | set x i next =>
      rw [Local.exact_prior hs hop] at hold
      rcases hold with hlt | ⟨hepoch, hlen, hrow⟩
      · exact Or.inl hlt
      refine Or.inr ⟨hepoch, Nat.lt_succ_of_lt hlen, ?_⟩
      by_cases hi : r.row = i
      · intro y hy
        cases next <;> simp [Local.result, Local.Group.put, Local.Group.get, Local.lookup, hi] at hy
        have hh := congrArg (fun z : Local.Group => z.writes.length) hy.2
        simp at hh
        omega
      · simpa only [Local.result, Local.get_other x next hi] using hrow
  · rwa [Local.unchanged hs hg]

theorem Dead.forever (h : Dead r a) (f : Future o n a b) : Dead r b := by
  induction f with
  | refl => exact h
  | ordinary _ he ih => exact ih.edit he
  | direct _ hr ih =>
    obtain ⟨_, _, _, _, hh, rfl, _⟩ := Reconcile.authorized hr
    exact ih.advance hh
  | delayed _ hf ih =>
    obtain ⟨x, ha, _, rfl⟩ := finish_iff.mp hf
    exact ih.advance (authority (active_iff.mp ha).2).2.2.2.1

theorem Dead.cannot_use (h : Dead r a) : live o n a r = none := by
  cases he : live o n a r with
  | none => rfl
  | some _ =>
    obtain ⟨_, _, hp, _, _, cred, hr, _⟩ := authority he
    exfalso
    rcases h with hold | ⟨_, hold | ⟨_, _, hx⟩⟩
    · rw [hp] at hold; exact Nat.lt_irrefl _ hold
    · rw [Local.registration_epoch hr] at hold; exact Nat.lt_irrefl _ hold
    · exact hx cred hr

theorem cannot_restart (h : Dead r a) (f : Future o n a s.base) :
    start w o n now s r = none := by
  cases hs : start w o n now s r with
  | none => rfl
  | some _ =>
    obtain ⟨_, _, hl, _⟩ := started hs
    rw [(h.forever f).cannot_use] at hl
    contradiction

theorem cannot_finish (h : Dead r a) (f : Future o n a s.base)
    (hp : ∃ key i, s.pending = some ⟨r, key, i⟩) : finish o n now s = none := by
  obtain ⟨key, i, hs⟩ := hp
  simp [finish, active, hs, Option.filter, (h.forever f).cannot_use (o := o) (n := n)]

end Flat.Recovery
