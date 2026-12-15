import Flat.External.Consumer

namespace Flat.External

open Policy Agile

/-- The witness an informed caller of the retained-root model would supply. -/
def witness (pol : Policies) (account : Account) (history : Option Path) : Path :=
  match pol account with
  | none => []
  | some filter => match filter.mode with
    | .current => []
    | .history _ => history.getD []

/-- Evaluating the actual history agrees exactly with the existing
consumer using its correct witness, even if the approval itself fails. -/
theorem stored (h : Hash) (pol : Policies) (protocol : Boundary.Protocol) (e : Env)
    (d : Domain) (s : Agile.State) (m : Demand) (a : Approval) :
    reference pol protocol e d s m a =
      Boundary.consume h pol protocol e d ⟨s,roots h s⟩ m a
        (witness pol m.account (s.ledger.paths a.group a.q.id)) := by
  have check : base e d (shell (erase s)) m a = base e d s m a := rfl
  simp only [reference,inspect,check,Boundary.consume,Boundary.inspect]
  cases hb : base e d s m a with
  | false => rfl
  | true =>
    cases hr : row s ⟨a.group,a.q.id⟩ with
    | none =>
      unfold row at hr
      simp [Boundary.describe,row,erase,hr]
    | some pair =>
      rcases pair with ⟨k,stamp⟩
      unfold row at hr
      simp only [Boundary.describe,row,erase,hr,↓reduceIte,Option.map_some,Option.any_some]
      cases hp : pol m.account with
      | none => simp [test,Boundary.evaluate,hp]
      | some filter =>
        cases mode : filter.mode <;> cases hs : s.ledger.paths a.group a.q.id <;>
          simp [test,Boundary.evaluate,evidence,witness,roots,pastAllowed,mode,hp,hs]

/-- Every sequence of actual owner calls can be lifted to the reference
history with the same successful actions and only the emitted events.
No sponsor or observer needs to be present during an owner mutation. -/
inductive Execution (d : Domain) (p : Reconcile.Plan) : Core → Journal → Prop where
  | start : Execution d p (erase (Agile.initial p)) [genesis d p]
  | next {s t e a r j} : Execution d p s j → applyAction e d s a r = some t →
      Execution d p t (record j (emitted d s a))

theorem lift {d : Domain} {p : Reconcile.Plan} {core : Core} {j : Journal}
    (run : Execution d p core j) : ∃ s, erase s = core ∧ History d p s j := by
  induction run with
  | start => exact ⟨_,rfl,.start⟩
  | next _ ok ih =>
    obtain ⟨s,rfl,history⟩ := ih
    rw [erasure] at ok
    obtain ⟨t,step,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨t,rfl,.next history step⟩

/-- Safety only needs sound inclusion. The reverse implication also
requires availability. The witness is scoped to the requested row. -/
theorem equivalent {s : Agile.State} {j : Journal} {p : Reconcile.Plan} {auth : Auth}
    {d : Domain} (run : History d p s j) (safe : Sound j auth) (available : Available j auth)
    (h : Hash) (pol : Policies) (protocol : Boundary.Protocol)
    (e : Env) (m : Demand) (a : Approval) :
    (∃ ls, accept pol protocol auth e d (erase s) m a ls = true) ↔
      Boundary.consume h pol protocol e d ⟨s,roots h s⟩ m a
        (witness pol m.account (s.ledger.paths a.group a.q.id)) = true := by
  rw [← stored]
  exact ⟨fun ⟨_,ok⟩ => no_false_positive run safe ok,can_present run available⟩

end Flat.External
