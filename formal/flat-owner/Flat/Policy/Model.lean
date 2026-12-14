import Flat.Recovery.Props

/-! A relying account evaluates the authorization path on *its chain*.
This observer runs alongside verified transitions. Its input must be
authenticated by the account, not supplied by an untrusted signer.
A deployment would need authenticated history or a commitment to the
observer's data. No change to a Safe's owner list or threshold is modelled. -/
namespace Flat.Policy

inductive Scheme where
  | reusable (verifier : Nat)
  | oneTime (verifier : Nat)
deriving DecidableEq

def scheme : Key → Scheme
  | .reusable v _ => .reusable v
  | .wots v .. => .oneTime v

inductive Use where
  | bootstrap | grant | possession | release | acceptance | recovery | claim
  | transaction | message
deriving DecidableEq

abbrev Fact := Use × Scheme
abbrev Policy := Account → Fact → Bool
abbrev Path := List Fact
abbrev Paths := Nat → Nat → Option Path

structure Ledger where
  current : Recovery.State
  paths : Paths

def singleton (plan : Reconcile.Plan) (path : Option Path) : Paths :=
  fun g i => if g = plan.group ∧ i = plan.id then path else none

def beginAt (plan : Reconcile.Plan) : Ledger :=
  ⟨Recovery.idle (Reconcile.clean plan), singleton plan (some [(.bootstrap, scheme plan.key)])⟩

/-- Fail closed if there is no evidence for the granting row. -/
def extend (l : Ledger) (g i : Nat) (role : Use) (extra : Path) : Option Path := do
  let (k, _) ← (l.current.base.book g).get i
  let history ← l.paths g i
  return (role, scheme k.key) :: (extra ++ history)

def possession (k : Credential) : Path :=
  match k.key with
  | .reusable v _ => [(.possession, .reusable v)]
  | .wots .. => []

def revised (l : Ledger) (r : Local.Request) : Paths :=
  fun g i =>
    if g ≠ r.target then l.paths g i
    else match r.op with
      | .retire _ => none
      | .set _ row next =>
        if i ≠ row then l.paths g i
        else next.bind fun k => extend l r.source r.actor .grant (possession k)

def change (w : Reconcile.Rules) (o : Nat) (l : Ledger) (era : Reconcile.Plan) (p : Local.Packet) :
    Option Ledger :=
  (Recovery.edit w o l.current era p).map fun t => ⟨t, revised l p.req⟩

def replace (w : Reconcile.Rules) (o n : Nat) (l : Ledger) (c : Reconcile.Consent) :
    Option Ledger :=
  (Recovery.reset w o n l.current c).map fun t =>
    ⟨t, singleton c.next (extend l c.group c.id .release [(.acceptance, scheme c.next.key)])⟩

def propose (w : Recovery.Evidence) (o n now : Nat) (l : Ledger) (r : Recovery.Ticket) :
    Option Ledger :=
  (Recovery.start w o n now l.current r).map fun t => ⟨t, l.paths⟩

def recover (o n now : Nat) (l : Ledger) : Option Ledger := do
  let t ← Recovery.finish o n now l.current
  let p ← Recovery.active o n l.current
  let r := p.ticket
  return ⟨t, singleton r.next (extend l r.group r.row .recovery [(.claim, scheme r.next.key)])⟩

def purpose : Purpose → Use
  | .tx .. => .transaction
  | .msg => .message

/-- The expected account comes from the relying party. The owner checks
its normal authorization rules before the relying party filters approvals. -/
def accepts (policy : Policy) (w : Reconcile.Rules) (o : Nat) (account : Account)
    (l : Ledger) (era : Reconcile.Plan) (group : Nat) (stamp : Local.Group) (q : Query) : Bool :=
  match (l.current.base.book group).get q.id, l.paths group q.id with
  | some (k, _), some history =>
    decide (q.account = account) &&
    Reconcile.accepts w o account.chain l.current.base era group stamp q &&
    policy account (purpose q.purpose, scheme k.key) && history.all (policy account)
  | _, _ => false

/-- A new ledger always starts with an authenticated bootstrap. -/
inductive Trace (o n : Nat) (facts : Recovery.Evidence) : Nat → Ledger → Prop where
  | genesis (t : Nat) (plan : Reconcile.Plan) : Trace o n facts t (beginAt plan)
  | wait {x y : Nat} {s : Ledger} : Trace o n facts x s → x ≤ y → Trace o n facts y s
  | update {t s u w era p} : Trace o n facts t s →
      change w o s era p = some u → Trace o n facts t u
  | direct {t s u w c} : Trace o n facts t s →
      replace w o n s c = some u → Trace o n facts t u
  | request {t s u r} : Trace o n facts t s →
      propose facts o n t s r = some u → Trace o n facts t u
  | complete {t s u} : Trace o n facts t s →
      recover o n t s = some u → Trace o n facts t u

end Flat.Policy
