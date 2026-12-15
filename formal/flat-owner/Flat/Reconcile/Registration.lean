import Flat.Reconcile.Props

/-! A registration is the same object for a payment credential and a recovery
issuer. Overwriting its row ends that registration on every forward history,
even if the same key is installed again. -/
namespace Flat.Reconcile

structure Registration where
  prior : Plan
  group : Nat
  row : Nat
  stamp : Local.Group
deriving DecidableEq

variable {o n : Nat} {r : Registration} {a b : State} {v : Rules}
  {domain : Plan} {p : Local.Packet}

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
def Dead (r : Registration) (s : State) : Prop :=
  r.prior.height < s.era.height ∨
    (r.prior = s.era ∧
     (r.stamp.epoch < (s.book r.group).epoch ∨
      (r.stamp.epoch = (s.book r.group).epoch ∧
       r.stamp.writes.length < (s.book r.group).writes.length ∧
       ∀ x, (s.book r.group).get r.row ≠ some (x, r.stamp))))

theorem after_write {cred : Credential} {x : Local.Group} {next : Option Credential}
    (hp : r.prior = a.era) (hr : (a.book r.group).get r.row = some (cred,r.stamp))
    (he : edit v o a domain p = some b) (hg : p.req.target = r.group)
    (hx : p.req.op = .set x r.row next) : Dead r b := by
  obtain ⟨_, hb, hs⟩ := Reconcile.edit_ok he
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

theorem Dead.later (h : Dead r a) (f : Run o n a b) : Dead r b := by
  induction f with
  | refl => exact h
  | change _ he ih => exact ih.edit he
  | reconcile _ hr ih =>
    obtain ⟨_, _, _, _, hh, rfl, _⟩ := authorized hr
    exact ih.advance hh

theorem Dead.absent (h : Dead r a) (hp : r.prior = a.era) (cred : Credential) :
    (a.book r.group).get r.row ≠ some (cred,r.stamp) := by
  intro hr
  rcases h with hold | ⟨_, hold | ⟨_, _, hx⟩⟩
  · rw [hp] at hold; exact Nat.lt_irrefl _ hold
  · rw [Local.registration_epoch hr] at hold; exact Nat.lt_irrefl _ hold
  · exact hx cred hr

end Flat.Reconcile
