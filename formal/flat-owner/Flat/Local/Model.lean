import Flat.Authority

/-! No global sequence. A group commitment is modelled by its exact contents
and history since retirement. A real digest needs its own refinement proof.
Signatures on a credential use the commitment at registration, so appending
a sibling does not invalidate existing signatures. -/
namespace Flat.Local

structure Group where
  epoch : Nat
  writes : List (Nat × Option Credential)
deriving DecidableEq

abbrev Book := Nat → Group

def Group.put (g : Group) (i : Nat) (k : Option Credential) : Group :=
  ⟨g.epoch, (i, k) :: g.writes⟩

/-- Return the credential together with the exact prefix that installed it. -/
def lookup (i : Nat) (epoch : Nat) : List (Nat × Option Credential) → Option (Credential × Group)
  | [] => none
  | (j, k) :: rest =>
    if i = j then k.map fun x => (x, ⟨epoch, (j, k) :: rest⟩)
    else lookup i epoch rest

def Group.get (g : Group) (i : Nat) := lookup i g.epoch g.writes

def bootstrap (group id verifier pk : Nat) : Book :=
  fun j => if j = group then
    (Group.mk 0 []).put id (some ⟨.reusable verifier pk, {manage := true, rotateSelf := true}⟩)
    else ⟨0, []⟩

inductive Op where
  | set (expected : Group) (id : Nat) (after : Option Credential)
  | retire (epoch : Nat)
deriving DecidableEq

structure Request where
  source : Nat
  actor : Nat
  registration : Group
  target : Nat
  op : Op
deriving DecidableEq

structure Packet where
  req : Request
  sig : Sig
  accept : Sig

/-- Separate signature domains for the issuer, new key and approvals. -/
structure Rules where
  authorize : Key → Nat → Request → Sig → Bool
  possess : Key → Nat → Request → Sig → Bool
  approvals : Nat → Group → World

def issuer (b : Book) (r : Request) := (b r.source).get r.actor

def expectedState (g : Group) : Op → Bool
  | .set expected .. => decide (g = expected)
  | .retire epoch => decide (g.epoch = epoch)

/-- Same group uses the flat permissions. Outside that group only a manager
can write. Credential indices are local, including when two indices coincide. -/
def permission (k : Credential) (r : Request) : Bool :=
  if r.source ≠ r.target then k.rights.manage
  else match r.op with
    | .retire _ => false
    | .set expected id after =>
      let before := (expected.get id).map fun (a, stamp) => Entry.mk a stamp.writes.length
      allowed true ⟨k, r.registration.writes.length⟩ ⟨r.actor, id, before, after⟩

def wellFormed (w : Rules) (o : Nat) (p : Packet) : Bool :=
  match p.req.op with
  | .retire _ => true
  | .set expected id none => (expected.get id).isSome
  | .set _ _ (some k) =>
    k.valid && match k.key with
      | .reusable .. => w.possess k.key o p.req p.accept
      | .wots .. => true

def ok (w : Rules) (o : Nat) (b : Book) (p : Packet) : Bool :=
  match issuer b p.req with
  | none => false
  | some (k, stamp) =>
    decide (stamp = p.req.registration) &&
    expectedState (b p.req.target) p.req.op &&
    permission k p.req &&
    wellFormed w o p &&
    w.authorize k.key o p.req p.sig

/-- A retirement advances the epoch and discards all local history. -/
def result : Op → Group
  | .set g i k => g.put i k
  | .retire epoch => ⟨epoch + 1, []⟩

def commit (b : Book) (r : Request) : Book :=
  fun i => if i = r.target then result r.op else b i

def applyPacket (w : Rules) (o : Nat) (b : Book) (p : Packet) : Option Book :=
  if ok w o b p then some (commit b p.req) else none

inductive Run (w : Rules) (o : Nat) : Book → Book → Prop where
  | refl (b : Book) : Run w o b b
  | next {b t u : Book} (p : Packet) :
      Run w o b t → applyPacket w o t p = some u → Run w o b u

def accepts (w : Rules) (o chain : Nat) (b : Book) (group : Nat)
    (stamp : Group) (q : Query) : Bool :=
  match (b group).get q.id with
  | none => false
  | some (k, registration) =>
    decide (q.account.chain = chain ∧ registration = stamp ∧
      stamp.epoch = (b group).epoch ∧ q.gen = stamp.writes.length) &&
    permits k.rights q && check (w.approvals group stamp) o k.key q

end Flat.Local
