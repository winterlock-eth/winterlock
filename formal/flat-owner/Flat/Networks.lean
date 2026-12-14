import Flat.Groups
import Flat.Example
import Flat.Restore

/-! Concrete registration, delivery and rollback schedules. As in Flat.Example,
all signatures supplied in these schedules are assumed available. The edit
and cut checks still enforce credentials, permissions, versions and counters.
No assumption of identical chain state or automatic message delivery. -/
namespace Flat.Groups.Networks

def rules : Rules := ⟨fun _ => Example.w, fun _ _ _ _ _ _ => true⟩
def initialBook := start 7 1 100 0
def old : Version := ⟨1, 0⟩
def laptop (pk : Nat) : Credential :=
  ⟨.reusable 1 pk, { tx := true, issueTree := true, rotateSelf := true }⟩
def add (pk : Nat) : Edit := ⟨old, 1, ⟨⟨7, 1, none, some (laptop pk)⟩, [], []⟩⟩
def root (chain : Nat) : Credential := ⟨.wots 0 (200 + chain) 10 3, payment ⟨chain, 42⟩⟩
def issue (chain : Nat) : Edit :=
  ⟨old, chain + 1, ⟨⟨1, chain + 1, none, some (root chain)⟩, [], []⟩⟩
def stop : Cut := ⟨old, 7, 0, []⟩

def book (ops : List Edit) := ops.foldlM (edit rules 99) initialBook
def applyCut (s : Option Book) := s.bind fun b => cut rules 99 b stop
def submit (s : Option Book) (p : Edit) := s.bind fun b => edit rules 99 b p
def vote (s : Option Book) (chain : Nat) (q : Query) (v : Version := old) :=
  s.map fun b => accepts rules 99 chain b v q
def paymentQuery (chain : Nat) : Query :=
  ⟨chain + 1, chain + 1, ⟨chain, 42⟩, .tx 10 0, 123, []⟩
def laptopQuery (chain : Nat) : Query :=
  { paymentQuery chain with id := 1, gen := 1 }

def shortBook := book [add 101, issue 1]
def longBook := book [add 101, issue 1, issue 2]

/-- Chain 1 has the first two edits. Chain 2 has all three. The second
chain continues to accept its own tree until delivery there. -/
theorem delayed_delivery :
    vote shortBook 1 (paymentQuery 1) = some true ∧
    vote (applyCut shortBook) 1 (paymentQuery 1) = some false ∧
    vote (applyCut shortBook) 1 (laptopQuery 1) = some false ∧
    vote longBook 2 (paymentQuery 2) = some true ∧
    vote longBook 2 (paymentQuery 1) = some false ∧
    vote (applyCut longBook) 2 (paymentQuery 2) = some false ∧
    (submit (applyCut shortBook) (issue 2)).isNone = true ∧
    (applyCut (applyCut shortBook)).isNone = true := by decide

/-- Editing and retiring do not commute. An early cut can leave the two
edit counters different. The next common edit cannot simply be replayed. -/
def replace : Edit := ⟨⟨1, 1⟩, 4, (add 103).call⟩
theorem different_counters :
    ((applyCut shortBook).map fun b => b.rows.counter) = some 2 ∧
    ((applyCut longBook).map fun b => b.rows.counter) = some 3 ∧
    (submit (applyCut shortBook) replace).isNone = true ∧
    (submit (applyCut longBook) replace).isSome = true := by decide

/-- Equal counters and equal group epochs still permit different keys
if two manager copies independently authorize edit 1. -/
def view (b : Option Book) :=
  b.map fun s => (s.rows.counter, s.epoch 1, (s.rows.atId 1).map fun a => a.cred.key)

theorem conflicting_manager_edits :
    (Restore.authorize Restore.backup 101).isSome = true ∧
    (Restore.authorize Restore.backup 102).isSome = true ∧
    view (book [add 101]) = some (1, 0, some (.reusable 1 101)) ∧
    view (book [add 102]) = some (1, 0, some (.reusable 1 102)) ∧
    view (applyCut (book [add 101])) = some (1, 1, none) ∧
    view (applyCut (book [add 102])) = some (1, 1, none) := by decide

/-- Removing the group does not rotate a secret. A manager can explicitly
grant that same key again. A copy can then sign *new* requests too. -/
def regrant : Edit := ⟨⟨1, 1⟩, 4, (add 101).call⟩
theorem same_key_again :
    view (submit (applyCut longBook) regrant) = some (4, 1, some (.reusable 1 101)) ∧
    vote (submit (applyCut longBook) regrant) 1 (laptopQuery 1) = some false ∧
    vote (submit (applyCut longBook) regrant) 1
      { laptopQuery 1 with gen := 4 } ⟨1, 1⟩ = some true := by decide

end Flat.Groups.Networks
