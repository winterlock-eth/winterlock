import Flat.Boundary.Consumer

/-! No per-row policy history, cache, subscriber list, or callback.
The exact group history stands for the pre-existing compact group layout.
Only the external consumer resolves historical evidence. -/
namespace Flat.External

open Policy Agile

structure Core where
  current : Reconcile.State
  catalog : Catalog

def erase (s : Agile.State) : Core := ⟨s.ledger.current.base,s.catalog⟩

/-- Supply constant empty ghost fields to share the authority predicates. -/
def shell (s : Core) : Agile.State :=
  ⟨⟨Recovery.idle s.current,fun _ _ => none⟩,s.catalog⟩

def propose (e : Env) (d : Domain) (s : Core) : Action → Option Core
  | .configure order sig =>
    if permitted e d (shell s) order sig then some ⟨s.current,toggle s.catalog order⟩ else none
  | .edit era packet =>
    if installable e (shell s) packet.req.op then
      (Reconcile.edit (rules e d s.catalog) d.owner s.current era packet).map (⟨·,s.catalog⟩)
    else none
  | .reset c x y =>
    (Reconcile.reset (rules e d s.catalog x y) d.owner d.chain s.current c).map
      (⟨·,afterReset s.catalog (scheme c.next.key)⟩)

def applyAction (e : Env) (d : Domain) (s : Core) (act : Action) (r : Row) :=
  (propose e d s act).filter fun t => manager e (shell t) r

theorem proposal (e : Env) (d : Domain) (s : Agile.State) (act : Action) :
    propose e d (erase s) act = (candidate e d s act).map erase := by
  cases act with
  | configure order sig =>
    have same : permitted e d (shell (erase s)) order sig = permitted e d s order sig := rfl
    simp only [propose,same,candidate]
    split <;> rfl
  | edit era p =>
    have same : installable e (shell (erase s)) p.req.op = installable e s p.req.op := by
      cases p.req.op <;> rfl
    simp only [propose,same,candidate]
    split <;> simp [change,Recovery.edit,erase,Function.comp_def]
  | reset _ _ _ => simp [propose,candidate,replace,Recovery.reset,erase,Function.comp_def,Recovery.idle]

/-- Every success and every failure is independent of the history observer. -/
theorem erasure (e : Env) (d : Domain) (s : Agile.State) (act : Action) (r : Row) :
    applyAction e d (erase s) act r = (Agile.step e d s act r).map erase := by
  rw [applyAction,proposal,Agile.step]
  cases candidate e d s act with
  | none => rfl
  | some t =>
    have same : manager e (shell (erase t)) r = manager e t r := rfl
    simp only [Option.map_some,Option.filter,same]
    split <;> rfl

/-- Name within a single canonical incarnation of an owner. The era and
epoch never wrap. The write index is the one at registration. -/
structure Ref where
  domain : Domain
  era : Nat
  group : Nat
  id : Nat
  epoch : Nat
  index : Nat
deriving DecidableEq

def name (d : Domain) (era g i : Nat) (stamp : Local.Group) : Ref :=
  ⟨d,era,g,i,stamp.epoch,stamp.writes.length⟩

def origin (d : Domain) (p : Reconcile.Plan) : Ref :=
  ⟨d,p.height,p.group,p.id,0,1⟩

structure Report where
  atRow : Ref
  account : Account
  nonce : Option Nat
  hash : Nat
  use : Use
  profile : Scheme

def inspect (e : Env) (d : Domain) (s : Core) (m : Demand) (a : Approval) : Option Report :=
  if base e d (shell s) m a then
    ((s.current.book a.group).get a.q.id).map fun (k,stamp) =>
      ⟨name d s.current.era.height a.group a.q.id stamp,
        m.account,m.nonce,m.hash,purpose a.q.purpose,scheme k.key⟩
  else none

/-- One successful installation produces one public link. Each list of
new facts has at most two elements. It contains no recursive evidence. -/
structure Link where
  child : Ref
  parent : Option Ref
  facts : Path
deriving DecidableEq

def genesis (d : Domain) (p : Reconcile.Plan) : Link :=
  ⟨origin d p,none,[(.bootstrap,scheme p.key)]⟩

def issue (d : Domain) (s : Core) (g i : Nat) (child : Ref) (role : Use) (extra : Path) :=
  ((s.current.book g).get i).map fun (k,stamp) =>
    Link.mk child (some (name d s.current.era.height g i stamp)) ((role,scheme k.key) :: extra)

/-- Called with the pre-state only on a committed transition. -/
def emitted (d : Domain) (s : Core) : Action → Option Link
  | .configure _ _ => none
  | .edit _ p =>
    match p.req.op with
    | .set old i (some k) => issue d s p.req.source p.req.actor
        (name d s.current.era.height p.req.target i (old.put i (some k))) .grant (Policy.possession k)
    | _ => none
  | .reset c _ _ => issue d s c.group c.id (origin d c.next) .release [(.acceptance,scheme c.next.key)]

end Flat.External
