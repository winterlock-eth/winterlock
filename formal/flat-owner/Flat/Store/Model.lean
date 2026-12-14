import Flat.Local.Limits

/-! A representation of the Local model with one header per group and a
direct lookup per row. The history is used only by the specification.
A deployment must provide separate typed encodings for the hash inputs. -/
namespace Flat.Store

abbrev Digest := Fin (2 ^ 256)
structure Head where
  epoch : Nat
  length : Nat
  digest : Digest
deriving DecidableEq

structure Hash where
  empty : Nat → Digest
  push : Head → Nat → Option Credential → Digest

def fresh (h : Hash) (epoch : Nat) : Head := ⟨epoch, 0, h.empty epoch⟩
def append (h : Hash) (x : Head) (i : Nat) (k : Option Credential) : Head :=
  ⟨x.epoch, x.length + 1, h.push x i k⟩

def compress (h : Hash) (x : Local.Group) : Head :=
  x.writes.foldr (fun (i, k) prev => append h prev i k) (fresh h x.epoch)

structure Table where
  head : Nat → Head
  raw : Nat → Nat → Option (Credential × Head)

/-- Retirement touches no credential rows. A lookup filters old epochs. -/
def read (s : Table) (g i : Nat) :=
  (s.raw g i).filter fun x => decide (x.2.epoch = (s.head g).epoch)

inductive Op where
  | set (expected : Head) (id : Nat) (after : Option Credential)
  | retire (epoch : Nat)
deriving DecidableEq

structure Request where
  source : Nat
  actor : Nat
  registration : Head
  target : Nat
  op : Op
deriving DecidableEq

structure Packet where
  req : Request
  sig : Sig
  accept : Sig

def encodeOp (h : Hash) : Local.Op → Op
  | .set x i k => .set (compress h x) i k
  | .retire n => .retire n

def encode (h : Hash) (r : Local.Request) : Request :=
  ⟨r.source, r.actor, compress h r.registration, r.target, encodeOp h r.op⟩

def pack (h : Hash) (p : Local.Packet) : Packet := ⟨encode h p.req, p.sig, p.accept⟩

structure Rules where
  authorize : Key → Nat → Request → Sig → Bool
  possess : Key → Nat → Request → Sig → Bool
  approvals : Nat → Head → World

def interpret (h : Hash) (w : Rules) : Local.Rules :=
  ⟨fun k o r => w.authorize k o (encode h r),
   fun k o r => w.possess k o (encode h r),
   fun g x => w.approvals g (compress h x)⟩

def expected (s : Table) (r : Request) : Bool :=
  match r.op with
  | .set x .. => decide (s.head r.target = x)
  | .retire n => decide ((s.head r.target).epoch = n)

def permission (s : Table) (k : Credential) (r : Request) : Bool :=
  if r.source ≠ r.target then k.rights.manage
  else match r.op with
    | .retire _ => false
    | .set _ i after =>
      let before := (read s r.target i).map fun (a, x) => Entry.mk a x.length
      allowed true ⟨k, r.registration.length⟩ ⟨r.actor, i, before, after⟩

def wellFormed (w : Rules) (o : Nat) (s : Table) (p : Packet) : Bool :=
  match p.req.op with
  | .retire _ => true
  | .set _ i none => (read s p.req.target i).isSome
  | .set _ _ (some k) =>
    k.valid && match k.key with
      | .reusable .. => w.possess k.key o p.req p.accept
      | .wots .. => true

def ok (w : Rules) (o : Nat) (s : Table) (p : Packet) : Bool :=
  match read s p.req.source p.req.actor with
  | none => false
  | some (a, x) =>
    decide (x = p.req.registration) && expected s p.req &&
    permission s a p.req && wellFormed w o s p && w.authorize a.key o p.req p.sig

def result (h : Hash) : Op → Head
  | .set x i k => append h x i k
  | .retire n => fresh h (n + 1)

def write (h : Hash) (s : Table) (r : Request) : Table :=
  ⟨fun j => if j = r.target then result h r.op else s.head j,
   match r.op with
   | .retire _ => s.raw
   | .set _ i k => fun j l =>
      if j = r.target ∧ l = i then k.map fun a => (a, result h r.op)
      else s.raw j l⟩

def applyPacket (h : Hash) (w : Rules) (o : Nat) (s : Table) (p : Packet) : Option Table :=
  if ok w o s p then some (write h s p.req) else none

def accepts (w : Rules) (o chain : Nat) (s : Table) (g : Nat) (stamp : Head) (q : Query) : Bool :=
  match read s g q.id with
  | none => false
  | some (k, registration) =>
    decide (q.account.chain = chain ∧ registration = stamp ∧
      stamp.epoch = (s.head g).epoch ∧ q.gen = stamp.length) &&
    permits k.rights q && check (w.approvals g stamp) o k.key q

def start (h : Hash) (g i v pk : Nat) : Table :=
  write h ⟨fun _ => fresh h 0, fun _ _ => none⟩
    ⟨g, i, fresh h 0, g, .set (fresh h 0) i (some
      ⟨.reusable v pk, {manage := true, rotateSelf := true}⟩)⟩

def row (h : Hash) (x : Local.Group) (i : Nat) :=
  (x.get i).map fun (a, stamp) => (a, compress h stamp)

structure Represents (h : Hash) (b : Local.Book) (s : Table) : Prop where
  header : ∀ g, s.head g = compress h (b g)
  lookup : ∀ g i, read s g i = row h (b g) i
  past : ∀ g i a x, s.raw g i = some (a, x) → x.epoch ≤ (s.head g).epoch

end Flat.Store
