import Flat.Payments

/-! A concrete trace to isolate the effect of granting independent credentials.
The verifier oracle accepts all signatures, as in Owner.Example. Scope, generation,
operation permissions and the nonce range must still pass. -/
namespace Flat.Example

def w : World := ⟨fun _ _ _ => true, fun _ _ _ _ _ _ _ _ _ _ _ => true⟩
def account : Account := ⟨1, 42⟩
def laptop : Credential :=
  ⟨.reusable 1 101, { tx := true, issueTree := true, rotateSelf := true, scope := .one account }⟩
def root : Credential := ⟨.wots 0 200 10 3, payment account⟩
def add : Call := ⟨⟨7, 1, none, some laptop⟩, [], []⟩
def issue : Call := ⟨⟨1, 2, none, some root⟩, [], []⟩
def revoke : Call := ⟨⟨7, 1, some ⟨laptop, 1⟩, none⟩, [], []⟩
def removeRoot : Call := ⟨⟨7, 2, some ⟨root, 2⟩, none⟩, [], []⟩
def tx : Query := ⟨2, 2, account, .tx 10 0, 123, []⟩

def run (d : Bool) (cs : List Call) : Option State :=
  cs.foldlM (step w 99 d) (init 7 1 100)

def verdict (cs : List Call) (q : Query) := (run true cs).map fun s => counts w 99 s q

theorem issuer_revoked_tree_survives :
    verdict [add, issue] tx = some true ∧
    verdict [add, issue, revoke] { tx with id := 1, gen := 1 } = some false ∧
    verdict [add, issue, revoke] tx = some true ∧
    verdict [add, issue, revoke, removeRoot] tx = some false := by decide

example : (run false [add, issue]).isNone = true := by decide
def other : Credential := { root with rights := payment ⟨2, 42⟩ }
example : (run true [add, ⟨⟨1, 2, none, some other⟩, [], []⟩]).isNone = true := by decide
example : (run true [add, ⟨⟨1, 1, some ⟨laptop, 1⟩,
    some {laptop with rights := {manage := true}}⟩, [], []⟩]).isNone = true := by decide
example : verdict [add, issue] {tx with purpose := .msg} = some false := by decide
example : verdict [add, issue] {tx with purpose := .tx 14 0} = some false := by decide
example : verdict [add, issue] {tx with account := ⟨2, 42⟩} = some false := by decide

end Flat.Example
