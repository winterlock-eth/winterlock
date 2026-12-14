/-! Experimental flat owner. One table of credentials, initially one manager.
An entry's identity is its index and generation. No index has special powers. -/
namespace Flat

structure Account where
  chain : Nat
  safe : Nat
deriving DecidableEq

inductive Scope where
  | all
  | one (account : Account)
deriving DecidableEq

def Scope.allows (s : Scope) (a : Account) : Bool :=
  s == .all || s == .one a

structure Rights where
  manage : Bool := false
  rotateSelf : Bool := false
  issueTree : Bool := false
  tx : Bool := false
  msg : Bool := false
  scope : Scope := .all
  recover : Bool := false
deriving DecidableEq

/-- Recovery is a standalone global permission. It never satisfies a manager witness. -/
def recoveryOnly : Rights := {recover := true}

def Rights.canRelease (r : Rights) : Bool := r.manage || r.recover

inductive Key where
  | reusable (verifier publicKey : Nat)
  | wots (verifier root start height : Nat)
deriving DecidableEq

structure Credential where
  key : Key
  rights : Rights
deriving DecidableEq

def payment (a : Account) : Rights := { tx := true, scope := .one a }

/-- The format of an admissible tree fixes its entire permission set. -/
def Credential.treeFor (c : Credential) (a : Account) : Bool :=
  match c.key with
  | .wots _ _ _ height => height > 0 && c.rights == payment a
  | _ => false

def Credential.valid (c : Credential) : Bool :=
  match c.key with
  | .reusable .. => !c.rights.recover || c.rights == recoveryOnly
  | .wots .. => match c.rights.scope with
    | .one a => c.treeFor a
    | .all => false

structure Entry where
  cred : Credential
  gen : Nat
deriving DecidableEq

structure State where
  counter : Nat
  atId : Nat → Option Entry

def init (id verifier pk : Nat) : State :=
  ⟨0, fun i => if i = id then some ⟨⟨.reusable verifier pk, { manage := true, rotateSelf := true }⟩, 0⟩
                else none⟩

/-- None → some registers, some → none revokes, some → some rotates.
The expected entry is part of the signed request, including its generation. -/
structure Change where
  actor : Nat
  target : Nat
  before : Option Entry
  after : Option Credential
deriving DecidableEq

abbrev Sig := List Nat

structure Call where
  op : Change
  sig : Sig
  accept : Sig

inductive Purpose where
  | tx (nonce : Nat) (which : Fin 2)
  | msg
deriving DecidableEq

structure Query where
  id : Nat
  gen : Nat
  account : Account
  purpose : Purpose
  hash : Nat
  sig : Sig

inductive Signed where
  | edit (owner number actorGen : Nat) (op : Change)
  | accept (owner number actorGen : Nat) (op : Change)
  | sign (owner : Nat) (qId generation : Nat) (account : Account) (purpose : Purpose) (hash : Nat)

structure World where
  verify : Key → Signed → Sig → Bool
  wots : (verifier root owner id gen : Nat) → Account → (start height index hash : Nat) → Sig → Bool

/-- The optional delegation experiment lets a transaction signer install only
a transaction-only WOTS root for an account already in its scope. -/
def canIssue (delegation : Bool) (r : Rights) (op : Change) : Bool :=
  match op.before, op.after with
  | none, some c => match c.rights.scope with
    | .one a => delegation && r.issueTree && r.tx && r.scope.allows a && c.treeFor a
    | .all => false
  | _, _ => false

def allowed (delegation : Bool) (e : Entry) (op : Change) : Bool :=
  if op.actor = op.target then
    match op.after with
    | some c => e.cred.rights.rotateSelf && c.rights == e.cred.rights
    | none => false
  else e.cred.rights.manage || canIssue delegation e.cred.rights op

/-- A new reusable key signs the change too. Installing a WOTS public root
does not consume a payment key or establish possession. -/
def newKeyOk (w : World) (owner n g : Nat) (c : Call) : Bool :=
  match c.op.after with
  | none => c.op.before.isSome
  | some k => k.valid && match k.key with
    | .reusable .. => w.verify k.key (.accept owner n g c.op) c.accept
    | .wots .. => true

def write (s : State) (op : Change) : State :=
  ⟨s.counter + 1, fun i => if i = op.target then op.after.map (fun k => ⟨k, s.counter + 1⟩)
                           else s.atId i⟩

def step (w : World) (owner : Nat) (delegation : Bool) (s : State) (c : Call) : Option State :=
  match s.atId c.op.actor with
  | none => none
  | some e =>
    if s.atId c.op.target = c.op.before ∧
       allowed delegation e c.op = true ∧
       w.verify e.cred.key (.edit owner (s.counter + 1) e.gen c.op) c.sig = true ∧
       newKeyOk w owner (s.counter + 1) e.gen c = true
    then some (write s c.op) else none

inductive Steps (w : World) (owner : Nat) (d : Bool) : State → State → Prop where
  | refl (s : State) : Steps w owner d s s
  | tail {s t u : State} (c : Call) : Steps w owner d s t →
      step w owner d t c = some u → Steps w owner d s u

def permits (r : Rights) (q : Query) : Bool :=
  r.scope.allows q.account && match q.purpose with
    | .tx .. => r.tx
    | .msg => r.msg

def check (w : World) (owner : Nat) (key : Key) (q : Query) : Bool :=
  match key with
  | .reusable .. =>
    w.verify key (.sign owner q.id q.gen q.account q.purpose q.hash) q.sig
  | .wots verifier root start height =>
    match q.purpose with
    | .msg => false
    | .tx nonce which =>
      decide (start ≤ nonce ∧ nonce - start < 2 ^ (height - 1)) &&
      w.wots verifier root owner q.id q.gen q.account start height
        ((nonce - start) * 2 + which.val) q.hash q.sig

def counts (w : World) (owner : Nat) (s : State) (q : Query) : Bool :=
  match s.atId q.id with
  | none => false
  | some e => decide (q.gen = e.gen) && permits e.cred.rights q && check w owner e.cred.key q

end Flat
