import Flat.Recovery.Props
import Flat.Reconcile.Registration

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
  exact Reconcile.stamp_bound h

def Ticket.registration (r : Ticket) : Reconcile.Registration :=
  ⟨r.prior,r.group,r.row,r.stamp⟩

def Dead (r : Ticket) (s : Reconcile.State) : Prop := Reconcile.Dead r.registration s

theorem after_veto (hl : live o n a r = some k)
    (he : Reconcile.edit v o a domain p = some b) (ht : Touches r p) : Dead r b := by
  obtain ⟨_, _, hp, _, _, cred, hr, _⟩ := authority hl
  obtain ⟨hg, _, _, hx⟩ := ht
  exact Reconcile.after_write (r := r.registration) hp hr he hg hx

theorem Dead.advance (h : Dead r a) (hh : a.era.height < b.era.height) : Dead r b :=
  Reconcile.Dead.advance h hh

theorem Dead.edit (h : Dead r a) (he : Reconcile.edit v o a domain p = some b) : Dead r b :=
  Reconcile.Dead.edit h he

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
    exact False.elim (Reconcile.Dead.absent h hp cred hr)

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
