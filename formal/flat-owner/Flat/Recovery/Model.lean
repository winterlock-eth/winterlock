import Flat.Reconcile.Props

/-! A manager can sign an offline authorization for one particular successor.
It is useless without that successor's claim. Only the two recovery roles
below can start a timer. Neither is an immediate Reconcile signature. -/
namespace Flat.Recovery

structure Ticket where
  owner : Nat
  chain : Nat
  prior : Reconcile.Plan
  group : Nat
  row : Nat
  stamp : Local.Group
  next : Reconcile.Plan
  extraWait : Nat
deriving DecidableEq

inductive Role where
  | grant
  | claim
deriving DecidableEq

abbrev Evidence := Key → Role → Ticket → Bool

/-- Only the manager's own registration is pinned. An unrelated enrolment
in the same group cannot veto recovery. The reset will erase all groups. -/
def live (owner chain : Nat) (s : Reconcile.State) (r : Ticket) : Option Key :=
  match (s.book r.group).get r.row with
  | none => none
  | some (a, registration) =>
    if r.owner = owner ∧ r.chain = chain ∧ r.prior = s.era ∧
       registration = r.stamp ∧ a.rights.manage = true ∧
       a.key ≠ r.next.key ∧ s.era.height < r.next.height then some a.key
    else none

structure Pending where
  ticket : Ticket
  key : Key
  submitted : Nat
deriving DecidableEq

def Pending.due (p : Pending) := p.submitted + p.ticket.extraWait + 1

structure State where
  base : Reconcile.State
  pending : Option Pending

def idle (s : Reconcile.State) : State := ⟨s, none⟩

/-- Dead requests occupy no effective slot, even if lazy deletion leaves
the old bytes in storage. The clock comes from this chain's inclusion time. -/
def active (o n : Nat) (s : State) : Option Pending :=
  s.pending.filter fun p => decide (live o n s.base p.ticket = some p.key)

def start (w : Evidence) (o n now : Nat) (s : State) (r : Ticket) : Option State :=
  match active o n s, live o n s.base r with
  | none, some key =>
    if w key .grant r && w r.next.key .claim r then
      some ⟨s.base, some ⟨r, key, now⟩⟩
    else none
  | _, _ => none

/-- Anyone can finalize the single live request after the delay.
A relayer cannot supply another destination or a different start time. -/
def finish (o n now : Nat) (s : State) : Option State :=
  match active o n s with
  | some p => if p.due ≤ now then some (idle (Reconcile.clean p.ticket.next)) else none
  | none => none

def edit (w : Reconcile.Rules) (o : Nat) (s : State) (era : Reconcile.Plan) (p : Local.Packet) :=
  (Reconcile.edit w o s.base era p).map fun t => State.mk t s.pending

def reset (w : Reconcile.Rules) (o n : Nat) (s : State) (c : Reconcile.Consent) :=
  (Reconcile.reset w o n s.base c).map idle

/-- One canonical chain. The clock is an environment input, not a stored
counter. It may stand still across steps but may not run backwards. -/
inductive Trace (facts : Evidence) (o n : Nat) : Nat → State → Prop where
  | initial (s : Reconcile.State) (now : Nat) : Local.Manager s.book → Trace facts o n now (idle s)
  | wait {s : State} {i j : Nat} : Trace facts o n i s → i ≤ j → Trace facts o n j s
  | propose {s t : State} {now : Nat} {r : Ticket} :
      Trace facts o n now s → start facts o n now s r = some t → Trace facts o n now t
  | update {s t : State} {now : Nat} {w : Reconcile.Rules} {era : Reconcile.Plan} {p : Local.Packet} :
      Trace facts o n now s → edit w o s era p = some t → Trace facts o n now t
  | direct {s t : State} {now : Nat} {w : Reconcile.Rules} {c : Reconcile.Consent} :
      Trace facts o n now s → reset w o n s c = some t → Trace facts o n now t
  | complete {s t : State} {now : Nat} :
      Trace facts o n now s → finish o n now s = some t → Trace facts o n now t

end Flat.Recovery
