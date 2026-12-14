import Flat.Policy.Props
import Flat.Local.Validity

/-! Candidate owner. The unbounded reference state retains the exact group
histories and authorization paths so refinements have something to match.
Each call is for one owner on one network. No mutable global registry. -/
namespace Flat.Agile

open Policy

structure Domain where
  owner : Nat
  chain : Nat
deriving DecidableEq

/-- A new format, parameter set, dependency set or runtime has a new ID.
The key field in Key represents a commitment to canonical public material. -/
structure Descriptor where
  oneTime : Bool
  adapter : Nat
  codeHash : Nat
  dependencies : Nat
  format : Nat
  parameters : Nat
deriving DecidableEq

def kind : Scheme → Bool
  | .reusable _ => false
  | .oneTime _ => true

def ident : Scheme → Nat
  | .reusable i | .oneTime i => i

inductive Phase where
  | fresh | enabled | retired
deriving DecidableEq

abbrev Catalog := Scheme → Phase

structure Row where
  group : Nat
  id : Nat
deriving DecidableEq

inductive Switch where
  | enable | retire
deriving DecidableEq

structure Order where
  era : Reconcile.Plan
  signer : Row
  stamp : Local.Group
  target : Scheme
  action : Switch
deriving DecidableEq

/-- Tagged signing inputs. A concrete codec must encode the full fields,
including the application/domain version, without ambiguous concatenation. -/
inductive Statement where
  | configure (d : Domain) (order : Order)
  | edit (d : Domain) (era : Reconcile.Plan) (r : Local.Request)
  | possession (d : Domain) (era : Reconcile.Plan) (r : Local.Request)
  | reset (role : Reconcile.Role) (c : Reconcile.Consent)
  | reusable (d : Domain) (era : Reconcile.Plan) (g : Nat) (stamp : Local.Group)
      (id gen : Nat) (a : Account) (purpose : Purpose) (hash : Nat)
  | leaf (d : Domain) (era : Reconcile.Plan) (g : Nat) (stamp : Local.Group)
      (id gen : Nat) (a : Account) (index hash : Nat)
deriving DecidableEq

structure Env where
  digest : Descriptor → Nat
  /-- Observed runtime and pinned dependencies. Missing evidence is failure. -/
  observe : Scheme → Option Descriptor
  verify : Key → Statement → Sig → Bool

def present (e : Env) (v : Scheme) : Bool :=
  (e.observe v).any fun x => decide (x.oneTime = kind v ∧ e.digest x = ident v)

def active (e : Env) (c : Catalog) (v : Scheme) : Bool :=
  decide (c v = .enabled) && present e v

def checkKey (e : Env) (c : Catalog) (k : Key) (m : Statement) (sig : Sig) :=
  active e c (scheme k) && e.verify k m sig

def checks (e : Env) (d : Domain) (c : Catalog) (era : Reconcile.Plan)
    (g : Nat) (stamp : Local.Group) : World where
  verify := fun k m sig => match m with
    | .sign _ i gen a p h => checkKey e c k (.reusable d era g stamp i gen a p h) sig
    | _ => false
  wots := fun v root _ i gen a start height idx h sig =>
    checkKey e c (.wots v root start height) (.leaf d era g stamp i gen a idx h) sig

def rules (e : Env) (d : Domain) (c : Catalog) (release accept : Sig := []) : Reconcile.Rules where
  signed := fun k role r => checkKey e c k (.reset role r)
    (match role with | .release => release | .accept => accept)
  ordinary := fun era =>
    { authorize := fun k _ r sig => checkKey e c k (.edit d era r) sig
      possess := fun k _ r sig => checkKey e c k (.possession d era r) sig
      approvals := checks e d c era }

structure State where
  ledger : Ledger
  catalog : Catalog

def only (v : Scheme) : Catalog := fun x => if x = v then .enabled else .fresh

def initial (p : Reconcile.Plan) : State :=
  ⟨beginAt p, only (scheme p.key)⟩

def row (s : State) (r : Row) := (s.ledger.current.base.book r.group).get r.id

/-- The witness is a lookup hint. An active profile does not imply the
operator possesses the secret or that a verifier will remain available. -/
def manager (e : Env) (s : State) (r : Row) : Bool :=
  (row s r).any fun (k, _) =>
    k.rights.manage && k.rights.scope == .all && !kind (scheme k.key) &&
    active e s.catalog (scheme k.key)

def canSwitch : Switch → Phase → Bool
  | .enable, .fresh => true
  | .retire, .fresh | .retire, .enabled => true
  | _, _ => false

def switchPhase : Switch → Phase
  | .enable => .enabled
  | .retire => .retired

def toggle (c : Catalog) (r : Order) : Catalog :=
  fun x => if x = r.target then switchPhase r.action else c x

def permitted (e : Env) (d : Domain) (s : State) (r : Order) (sig : Sig) : Bool :=
  (row s r.signer).any fun (k, stamp) =>
    manager e s r.signer && decide (stamp = r.stamp ∧ r.era = s.ledger.current.base.era) &&
    canSwitch r.action (s.catalog r.target) &&
    (r.action == .retire || present e r.target) &&
    e.verify k.key (.configure d r) sig

/-- Scoped management would be misleading. A manager can issue other
managers. Check admission even for a root with no possession signature. -/
def installable (e : Env) (s : State) : Local.Op → Bool
  | .set _ _ (some k) => active e s.catalog (scheme k.key) &&
      (!k.rights.manage || k.rights.scope == .all)
  | _ => true

/-- A reset clears unused admissions too. A permanent tombstone survives. -/
def afterReset (c : Catalog) (next : Scheme) : Catalog :=
  fun x => if c x = .retired then .retired else only next x

inductive Action where
  | configure (r : Order) (sig : Sig)
  | edit (era : Reconcile.Plan) (p : Local.Packet)
  | reset (c : Reconcile.Consent) (release accept : Sig)

def candidate (e : Env) (d : Domain) (s : State) : Action → Option State
  | .configure r sig =>
    if permitted e d s r sig then some ⟨s.ledger, toggle s.catalog r⟩ else none
  | .edit era p =>
    if installable e s p.req.op then
      (change (rules e d s.catalog) d.owner s.ledger era p).map (⟨·, s.catalog⟩)
    else none
  | .reset c release accept =>
    (replace (rules e d s.catalog release accept) d.owner d.chain s.ledger c).map
      (⟨·, afterReset s.catalog (scheme c.next.key)⟩)

def step (e : Env) (d : Domain) (s : State) (a : Action) (survivor : Row) : Option State :=
  (candidate e d s a).filter (fun t => manager e t survivor)

inductive Run (d : Domain) : State → State → Prop where
  | refl (s : State) : Run d s s
  | next {s t u e a survivor} : Run d s t → step e d t a survivor = some u → Run d s u

/-- The account, purpose and digest are supplied by the relying application
or independently reconstructed by the integration. A proof may choose
which of the two leaves signs the same transaction. -/
structure Demand where
  account : Account
  nonce : Option Nat
  hash : Nat

def nonceOf : Purpose → Option Nat
  | .msg => none
  | .tx n _ => some n

def matchesDemand (d : Domain) (m : Demand) (q : Query) : Bool :=
  decide (m.account.chain = d.chain ∧ q.account = m.account ∧
    nonceOf q.purpose = m.nonce ∧ q.hash = m.hash)

structure Approval where
  era : Reconcile.Plan
  group : Nat
  stamp : Local.Group
  q : Query

def base (e : Env) (d : Domain) (s : State) (m : Demand) (a : Approval) : Bool :=
  matchesDemand d m a.q &&
  Reconcile.accepts (rules e d s.catalog) d.owner d.chain s.ledger.current.base
    a.era a.group a.stamp a.q

end Flat.Agile
