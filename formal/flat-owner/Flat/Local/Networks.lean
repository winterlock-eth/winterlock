import Flat.Local.Safety
import Flat.Example
import Flat.Restore

/-! The two schedules of Flat.Groups.Networks with local commitments.
Signatures are assumed available. The issuer, registration, permissions,
target state, chain and query shape must still pass the actual rules. -/
namespace Flat.Local.Networks

def rules : Rules := ⟨fun _ _ _ _ => true, fun _ _ _ _ => true, fun _ _ => Example.w⟩
def genesis := bootstrap 0 7 1 100
def empty : Group := ⟨0, []⟩
def cleared : Group := ⟨1, []⟩
def laptop (pk : Nat) : Credential :=
  ⟨.reusable 1 pk, { tx := true, issueTree := true, rotateSelf := true }⟩
def root (chain : Nat) : Credential := ⟨.wots 0 (200 + chain) 10 3, payment ⟨chain, 42⟩⟩

def admin (g : Nat) (op : Op) : Packet := ⟨⟨0, 7, genesis 0, g, op⟩, [], []⟩
def add (pk : Nat) := admin 1 (.set empty 1 (some (laptop pk)))
def first (pk : Nat) := empty.put 1 (some (laptop pk))
def second := (first 101).put 2 (some (root 1))
def third := second.put 3 (some (root 2))
def issue (x : Group) (chain : Nat) : Packet :=
  ⟨⟨1, 1, first 101, 1, .set x (chain + 1) (some (root chain))⟩, [], []⟩
def one := issue (first 101) 1
def two := issue second 2
def stop := admin 1 (.retire 0)
def replace := admin 1 (.set cleared 1 (some (laptop 103)))
def installed := cleared.put 1 (some (laptop 103))
def shortPath := [add 101, one]
def longPath := [add 101, one, two]
def run (ps : List Packet) := ps.foldlM (applyPacket rules 99) genesis
def state (ps : List Packet) (g : Nat := 1) := (run ps).map fun b => b g
def vote (ps : List Packet) (chain : Nat) (stamp : Group) (q : Query) :=
  (run ps).map fun b => accepts rules 99 chain b 1 stamp q
def paymentQuery (chain : Nat) : Query :=
  ⟨chain + 1, chain + 1, ⟨chain, 42⟩, .tx 10 0, 123, []⟩

theorem same_replacement :
    state shortPath = some second ∧ state longPath = some third ∧
    state (shortPath ++ [stop]) = some cleared ∧
    state (longPath ++ [stop]) = some cleared ∧
    state (shortPath ++ [stop, two]) = none ∧
    state (shortPath ++ [stop, replace]) = some installed ∧
    state (longPath ++ [stop, replace]) = some installed ∧
    state (longPath ++ [stop, replace, stop]) = none := by decide

/-- Adding another tree leaves the existing registration usable. -/
theorem delivery :
    vote shortPath 1 second (paymentQuery 1) = some true ∧
    vote longPath 1 second (paymentQuery 1) = some true ∧
    vote longPath 2 second (paymentQuery 1) = some false ∧
    vote (shortPath ++ [stop]) 1 second (paymentQuery 1) = some false ∧
    vote longPath 2 third (paymentQuery 2) = some true ∧
    vote (longPath ++ [stop, replace]) 2 third (paymentQuery 2) = some false := by decide

def phone := admin 2 (.set empty 1 (some (laptop 104)))
theorem independent_phone :
    state [phone, add 101, one] = some second ∧
    state [add 101, one, phone] = some second ∧
    state [add 101, one, phone, stop] 2 = some (first 104) := by decide

/-- A copied pre-edit manager log still permits conflicting first edits.
Equal history lengths do not make a follow-up on branch 101 valid on 102.
Use the same manager for the follow-up to isolate the target check. -/
def follow := admin 1 (.set (first 101) 2 (some (root 1)))
theorem copied_manager :
    (Restore.authorize Restore.backup 101).isSome = true ∧
    (Restore.authorize Restore.backup 102).isSome = true ∧
    state [add 101] = some (first 101) ∧ state [add 102] = some (first 102) ∧
    (first 101).writes.length = (first 102).writes.length ∧
    (first 101).epoch = (first 102).epoch ∧ first 101 ≠ first 102 ∧
    state [add 101, follow] = some second ∧ state [add 102, follow] = none ∧
    state [add 101, stop, replace] = some installed ∧
    state [add 102, stop, replace] = some installed := by decide

def rotate := admin 0 (.set (genesis 0) 7
  (some ⟨.reusable 2 105, {manage := true, rotateSelf := true}⟩))

theorem stale_manager :
    (run [add 101, rotate]).isSome = true ∧
    state [add 101, rotate, stop] = none ∧
    state [add 101, stop, rotate, replace] = none ∧
    state [add 101, stop, replace, rotate] = some installed := by decide

theorem restricted :
    state [add 101, {one with req := {one.req with target := 2, op := .set empty 2 (some (root 1))}}] = none ∧
    state [add 101, {one with req := {one.req with op := .retire 0}}] = none ∧
    state [admin 0 (.retire 0)] = none := by decide

end Flat.Local.Networks
