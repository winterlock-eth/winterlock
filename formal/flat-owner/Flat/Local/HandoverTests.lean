import Flat.Local.Handover
import Flat.Local.Networks

namespace Flat.Local.HandoverTests
open Networks Handover

def successor : Destination := ⟨2,8,3,200⟩
def appoint (x : Group) : Packet := ⟨grant successor 0 7 x, [], []⟩
def retireOld (g epoch : Nat) : Packet := ⟨cut successor g epoch, [], []⟩
def a := [add 101, one, rotate]
def z := [add 102, stop, replace]
def fromA := appoint (result rotate.req.op)
def fromZ := appoint (genesis 0)
def shared := [retireOld 0 0, retireOld 1 1]
def finishA := a ++ [fromA, retireOld 1 0] ++ shared
def finishZ := z ++ [fromZ] ++ shared
def resume : Packet :=
  ⟨⟨2,8,successor.stamp,1,.set ⟨2,[]⟩ 1 (some (laptop 201))⟩, [], []⟩

/-- Different manager registrations and different laptop epochs. On A
the first retirement catches up with Z. Both can then reuse the suffix. -/
theorem uneven :
    state (a ++ [fromZ]) 2 = none ∧ state (z ++ [fromA]) 2 = none ∧
    state (a ++ [fromA] ++ shared) 1 = none ∧
    state finishA 2 = some successor.stamp ∧ state finishZ 2 = some successor.stamp ∧
    state finishA 0 = some cleared ∧ state finishZ 0 = some cleared ∧
    state finishA 1 = some ⟨2,[]⟩ ∧ state finishZ 1 = some ⟨2,[]⟩ ∧
    state (finishA ++ [resume]) = state (finishZ ++ [resume]) ∧
    (run (finishA ++ [resume])).isSome = true := by decide

/-- Between installation and cleanup the old laptop still signs, and the
old manager can even remove the incoming manager. -/
def withdraw : Packet := admin 2 (.retire 0)
theorem interrupted :
    vote (a ++ [fromA]) 1 second (paymentQuery 1) = some true ∧
    vote finishA 1 second (paymentQuery 1) = some false ∧
    state (z ++ [fromZ, withdraw]) 2 = some cleared ∧
    state (z ++ [fromZ, withdraw] ++ shared) 2 = none ∧
    state (finishZ ++ [withdraw]) 2 = none := by decide

end Flat.Local.HandoverTests
