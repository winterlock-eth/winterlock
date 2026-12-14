import Flat.Policy.Props

/-! A bounded acceptance scenario. Owner 99 uses one personal and two shared
Safes, each on two networks. The fixture accepts the named edit signatures
as available. Approval tags are deterministic test data, not cryptography.
One user contributes a single owner decision, irrespective of how many
credentials work. Safe execution and co-owner thresholds are outside this model. -/
namespace Flat.Policy.Migration

def genesis : Reconcile.Plan := ⟨0, 0, 7, 1, 100⟩
def first := (Reconcile.clean genesis).book 0
def newManager : Credential := ⟨.reusable 2 200, {manage := true, rotateSelf := true}⟩
def changed := first.put 7 (some newManager)
def empty : Local.Group := ⟨0, []⟩

structure Laptop where
  group : Nat
  deviceVerifier : Nat
  treeVerifier : Nat
  pk : Nat

def old : Laptop := ⟨1, 3, 5, 301⟩
def fresh : Laptop := ⟨2, 4, 6, 401⟩

def laptop (d : Laptop) : Credential :=
  ⟨.reusable d.deviceVerifier d.pk, {tx := true, msg := true, issueTree := true}⟩
def deviceStamp (d : Laptop) := empty.put 1 (some (laptop d))
def account (network safe : Nat) : Account := ⟨network, safe⟩
def accounts (network : Nat) := [account network 41, account network 42, account network 43]
def root (d : Laptop) (a : Account) := d.pk * 10000 + a.chain * 100 + a.safe
def tree (d : Laptop) (a : Account) : Credential :=
  ⟨.wots d.treeVerifier (root d a) 10 3, payment a⟩

def grant (manager : Local.Group) (d : Laptop) : Local.Packet :=
  ⟨⟨0, 7, manager, d.group, .set empty 1 (some (laptop d))⟩, [], []⟩
def rotate : Local.Packet := ⟨⟨0, 7, first, 0, .set first 7 (some newManager)⟩, [], []⟩
def retire : Local.Packet := ⟨⟨0, 7, changed, old.group, .retire 0⟩, [], []⟩

def enrol (d : Laptop) (prior : Local.Group) (a : Account) : Local.Packet :=
  ⟨⟨d.group, 1, deviceStamp d, d.group, .set prior a.safe (some (tree d a))⟩, [], []⟩
def append (d : Laptop) (prior : Local.Group) (a : Account) :=
  prior.put a.safe (some (tree d a))
def enrolAll (d : Laptop) (n : Nat) : List Local.Packet :=
  let a := account n 41
  let b := account n 42
  let c := account n 43
  let one := append d (deviceStamp d) a
  let two := append d one b
  [enrol d (deviceStamp d) a, enrol d one b, enrol d two c]

def stamp (d : Laptop) (a : Account) :=
  ((accounts a.chain).filter (fun x => x.safe ≤ a.safe)).foldl (append d) (deviceStamp d)

def before (n : Nat) := [grant first old] ++ enrolAll old n
def overlap (n : Nat) := before n ++ [rotate, grant changed fresh] ++ enrolAll fresh n
def after (n : Nat) := overlap n ++ [retire]
def permittedOps := (after 1 ++ after 2).map Local.Packet.req

def checks : World where
  verify := fun key signed sig => match key, signed with
    | .reusable verifier pk, .sign owner _ _ a .msg hash =>
      sig == [verifier, pk, owner, a.chain, a.safe, hash]
    | _, _ => false
  wots := fun verifier r owner _ _ a _ _ index hash sig =>
    sig == [verifier, r, owner, a.chain, a.safe, index, hash]

def rules : Reconcile.Rules where
  signed := fun _ _ _ => false
  ordinary := fun era =>
    { authorize := fun _ owner op _ => owner == 99 && era == genesis && permittedOps.contains op
      possess := fun _ owner op _ => owner == 99 && era == genesis && permittedOps.contains op
      approvals := fun _ _ => checks }

def run (ops : List Local.Packet) : Option Ledger :=
  ops.foldlM (fun s p => change rules 99 s genesis p) (beginAt genesis)

def tx (d : Laptop) (a : Account) : Query :=
  ⟨a.safe, (stamp d a).writes.length, a, .tx 10 0, 123,
    [d.treeVerifier, root d a, 99, a.chain, a.safe, 0, 123]⟩
def message (d : Laptop) (a : Account) : Query :=
  ⟨1, 1, a, .msg, 124, [d.deviceVerifier, d.pk, 99, a.chain, a.safe, 124]⟩

def both (policy : Policy) (l : Ledger) (d : Laptop) (a : Account) (expected : Bool) :=
  (accepts policy rules 99 a l genesis d.group (stamp d a) (tx d a) == expected) &&
  (accepts policy rules 99 a l genesis d.group (deviceStamp d) (message d a) == expected)

def openPolicy : Policy := fun _ _ => true
def treasury : Policy := fun a fact =>
  a.safe != 43 || (fact != (.transaction, .oneTime 5) && fact != (.grant, .reusable 3))

def allThree (ops : List Local.Packet) (n : Nat) (oldOk newOk : Bool) : Bool :=
  (run ops).any fun l => (accounts n).all fun a =>
    both openPolicy l old a oldOk && both openPolicy l fresh a newOk

theorem before_switch : allThree (before 1) 1 true false = true ∧
    allThree (before 2) 2 true false = true := by decide

theorem during_switch : allThree (overlap 1) 1 true true = true ∧
    allThree (overlap 2) 2 true true = true := by decide

theorem interrupted : allThree (after 1) 1 false true = true ∧
    allThree (overlap 2) 2 true true = true := by decide

theorem completed : allThree (after 1) 1 false true = true ∧
    allThree (after 2) 2 false true = true := by decide

/-- The same active approval can be rejected for its payment verifier or
for an earlier issuer, without affecting the member's other Safe. -/
def filters : Bool := (run (overlap 1)).any fun l =>
  let a := account 1 43
  let denyIssuer : Policy := fun _ f => f != (.grant, .reusable 3)
  let denyLeaf : Policy := fun _ f => f != (.transaction, .oneTime 5)
  accepts treasury rules 99 (account 1 41) l genesis old.group
    (stamp old (account 1 41)) (tx old (account 1 41)) &&
  !(accepts denyIssuer rules 99 a l genesis old.group (stamp old a) (tx old a)) &&
  !(accepts denyLeaf rules 99 a l genesis old.group (stamp old a) (tx old a)) &&
  both treasury l fresh a true &&
  !(accepts openPolicy rules 99 (account 2 43) l genesis old.group (stamp old a) (tx old a)) &&
  !(accepts openPolicy rules 99 a l genesis old.group (stamp old a)
     {tx old a with sig := [6, root old a, 99, 1, 43, 0, 123]})

theorem policy_separation : filters = true := by decide

end Flat.Policy.Migration
