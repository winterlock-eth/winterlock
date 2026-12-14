import Flat.Safe.Effect
import Flat.Safe.Examples

/-! Non-vacuity checks with symbolic authorization and no real signatures.
Use the same owner, account and nonce as the copy tests. -/
namespace Flat.Safe.LeafTests
open Examples Leaf Effect

def env : Owner.Env := ⟨1,99,fun _ _ => false⟩
def clean : Owner.World :=
  ⟨fun _ _ _ => true,fun _ _ _ _ _ _ _ _ _ _ => false⟩
def leaf : Leaf.Id := ⟨201,1,99,42,0,1,10,0⟩
def setup := Owner.run clean env (Owner.init ⟨1,100⟩)
  [.admin (.set 0 none (some ⟨1,101⟩)) [] [],.enrol 42 0 201 3 10 []]
def verdict (w : Owner.World) (base : Rules) (n : Nat) (t : Tx)
    (which : Fin 2) (others : List Vote := []) : Option Bool :=
  let v : Vote := ⟨99,0,Local.Networks.empty,⟨0,0,t.account,.tx t.nonce which,hash t,[]⟩⟩
  setup.map fun s =>
    commits (plug w env s base) n ⟨t,v :: others,true,false,true⟩

theorem live_nonce :
    verdict clean config 10 a 0 = some false ∧
    verdict (expose clean leaf) config 10 a 0 = some true ∧
    verdict (expose clean leaf) config 10 b 0 = some true ∧
    verdict (expose clean leaf) config 10 a 1 = some false ∧
    verdict (expose clean leaf) config 11 a 0 = some false ∧
    verdict (expose clean leaf) config 11 {a with nonce := 11} 0 = some false := by decide

theorem still_needs_cosigner :
    verdict (expose clean leaf) twoOwners 10 a 0 = some false ∧
    verdict (expose clean leaf) twoOwners 10 a 0 [otherVote] = some true ∧
    verdict (expose clean leaf) twoOwners 10 b 0 [otherVote] = some false := by decide

/-- A future leaf can matter as soon as the nonce catches up. -/
theorem future_nonce :
    let later := {leaf with index := 2}
    let future := {a with nonce := 11}
    verdict (expose clean later) config 10 future 0 = some false ∧
    verdict (expose clean later) config 11 future 0 = some true ∧
    verdict (expose clean later) config 12 future 0 = some false := by decide

end Flat.Safe.LeafTests
