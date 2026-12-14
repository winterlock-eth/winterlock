import Flat.Local.Limits

/-! A cooperative reset of a single owner on several chains. Each network
executes only its own approval. Identical successor plans start identical books.
Ordinary edits do not increment the reset generation. -/
namespace Flat.Reconcile

/-- The complete plan also names the signature domain after a reset. Two
different successors at the same height have different domains. -/
structure Plan where
  height : Nat
  group : Nat
  id : Nat
  verifier : Nat
  pk : Nat
deriving DecidableEq

def Plan.key (p : Plan) : Key := .reusable p.verifier p.pk

structure State where
  era : Plan
  book : Local.Book

def clean (p : Plan) : State :=
  ⟨p, Local.bootstrap p.group p.id p.verifier p.pk⟩

/-- Both signatures cover the same local statement with different roles.
The releasing credential's group is pinned exactly. A reset discards ALL other groups
even if they were edited after signing. The successor contains no branch data. -/
structure Consent where
  owner : Nat
  chain : Nat
  prior : Plan
  group : Nat
  id : Nat
  expected : Local.Group
  next : Plan
deriving DecidableEq

inductive Role where
  | release
  | accept
deriving DecidableEq

/-- The signature oracle says which authenticated statements are available.
Ordinary signatures (including proof of possession and approvals) must also
be bound to the full era. As in Local, encodings and cryptography are abstract. -/
structure Rules where
  signed : Key → Role → Consent → Bool
  ordinary : Plan → Local.Rules

def ready (w : Rules) (owner chain : Nat) (s : State) (c : Consent) : Bool :=
  match (s.book c.group).get c.id with
  | none => false
  | some (a, _) =>
    decide (c.owner = owner ∧ c.chain = chain ∧ c.prior = s.era ∧
      c.expected = s.book c.group ∧ s.era.height < c.next.height ∧ a.key ≠ c.next.key) &&
    a.rights.canRelease && w.signed a.key .release c && w.signed c.next.key .accept c

def reset (w : Rules) (owner chain : Nat) (s : State) (c : Consent) : Option State :=
  if ready w owner chain s c then some (clean c.next) else none

/-- No bare Local packet is accepted through this interface. The old
per-group edit, self-rotation and retirement rules still apply within an era. -/
def edit (w : Rules) (owner : Nat) (s : State) (domain : Plan) (p : Local.Packet) : Option State :=
  if domain = s.era then
    (Local.applyPacket (w.ordinary domain) owner s.book p).map (fun b => ⟨domain, b⟩)
  else none

def accepts (w : Rules) (owner chain : Nat) (s : State) (domain : Plan)
    (group : Nat) (stamp : Local.Group) (q : Query) : Bool :=
  decide (domain = s.era) &&
    Local.accepts (w.ordinary domain) owner chain s.book group stamp q

/-- New signatures may become available at any step. The owner and chain
are fixed along a local history. There is no transition for a chain rollback. -/
inductive Run (owner chain : Nat) : State → State → Prop where
  | refl (s : State) : Run owner chain s s
  | change {s t u : State} {w : Rules} {domain : Plan} {p : Local.Packet} :
      Run owner chain s t → edit w owner t domain p = some u → Run owner chain s u
  | reconcile {s t u : State} {w : Rules} {c : Consent} :
      Run owner chain s t → reset w owner chain t c = some u → Run owner chain s u

end Flat.Reconcile
