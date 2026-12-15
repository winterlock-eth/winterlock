import Flat.Safe.Effect
import Flat.Safe.Examples
import Flat.Agile.Examples

/-! Use the integrated machine's two-Safe fixture. An empty signature fails
the symbolic verifier unless we grant success at exactly this leaf. -/
namespace Flat.Safe.LeafTests
open Examples (alice a b hash config twoOwners otherVote)
open Leaf Effect
open Agile.Examples (domain device env execute both retiredGroup off recovery)
open Policy.Migration (genesis changed stamp root tree)

def registration : Reconcile.Registration :=
  ⟨genesis,device.group,alice.safe,stamp device alice⟩
def leaf : Leaf.Id := ⟨domain,registration,alice,device.treeVerifier,root device alice,10,3,0⟩
def verdict (e : Agile.Env) (base : Rules) (n : Nat) (t : Tx)
    (which : Fin 2) (others : List Vote := []) (ops := both)
    (reg := registration) : Option Bool :=
  let v : Vote := ⟨99,reg.group,reg.stamp,
    ⟨reg.row,reg.stamp.writes.length,t.account,.tx t.nonce which,hash t,[]⟩⟩
  (execute ops).map fun s =>
    commits (plug e domain s.state base) n ⟨t,v :: others,true,false,true⟩

theorem live_nonce :
    verdict env config 10 a 0 = some false ∧
    verdict (expose env leaf) config 10 a 0 = some true ∧
    verdict (expose env leaf) config 10 b 0 = some true ∧
    verdict (expose env leaf) config 10 a 1 = some false ∧
    verdict (expose env leaf) config 11 a 0 = some false ∧
    verdict (expose env leaf) config 11 {a with nonce := 11} 0 = some false := by decide

theorem still_needs_cosigner :
    verdict (expose env leaf) twoOwners 10 a 0 = some false ∧
    verdict (expose env leaf) twoOwners 10 a 0 [otherVote] = some true ∧
    verdict (expose env leaf) twoOwners 10 b 0 [otherVote] = some false := by decide

/-- A future leaf can matter as soon as the nonce catches up. -/
theorem future_nonce :
    let later := {leaf with index := 2}
    let future := {a with nonce := 11}
    verdict (expose env later) config 10 future 0 = some false ∧
    verdict (expose env later) config 11 future 0 = some true ∧
    verdict (expose env later) config 12 future 0 = some false := by decide

theorem retired :
    verdict (expose env leaf) config 10 a 0 [] retiredGroup = some false ∧
    verdict (expose env leaf) config 10 a 0 [] off = some false ∧
    verdict (expose env leaf) config 10 a 0 [] recovery = some false := by decide

/-- Reinstall exactly the same tree. Only the fresh registration matches. -/
def reinstall := both ++ [Agile.Examples.write ⟨⟨0,7,changed,device.group,
  .set registration.stamp alice.safe (some (tree device alice))⟩,[],[]⟩]
def fresh := {registration with
  stamp := registration.stamp.put alice.safe (some (tree device alice))}

theorem changed_registration :
    verdict (expose env leaf) config 10 a 0 [] reinstall = some false ∧
    verdict (expose env leaf) config 10 a 0 [] reinstall fresh = some false ∧
    verdict (expose env {leaf with registration := fresh}) config 10 a 0 [] reinstall fresh =
      some true := by decide

end Flat.Safe.LeafTests
