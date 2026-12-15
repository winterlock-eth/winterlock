import FlatV.LivePresence
import FlatV.RowLaw

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 120000
variable {s : Sevm} {b u d : Devm} {z f n G : Nat} {M : Mem}
    {tag t w : B256} {S : List B256} {r : RowData} {o : Outcome}

def stored (s : Sevm) (b : Devm) (z : Nat) := rowData (words s b) (mapSlot z 3)

structure Enabled (s : Sevm) (b : Devm) (id : Nat) : Prop where
  gate : Gate s b id
  checked : ProfileMatches b (evmProfile s b id)
  adapter : (b.getCode (Nat.toB256 (evmProfile s b id).adapter).toAdr).size < 2^256
  dependency : Nat.toB256 (evmProfile s b id).dependency ≠ 0 → (b.getCode (Nat.toB256 (evmProfile s b id).dependency).toAdr).size < 2^256

structure CanManage (s : Sevm) (b : Devm) (z : Nat) : Prop where
  width : z < 2^128
  era : words s b 0 % 2^64 = (stored s b z).era
  epoch : rowHead (words s b) z = (stored s b z).epoch
  bit : (stored s b z).rights.testBit 0 = true
  enabled : Enabled s b (stored s b z).id

theorem Enabled.of_reads {id : Nat} (ok : Enabled s b id) (gate : Gate s u id)
    (profile : evmProfile s u id = evmProfile s b id)
    (code : u.getCode = b.getCode) : Enabled s u id := by
  refine ⟨gate,?_,?_,?_⟩
  · rw [profile]
    have checked := ok.checked
    simp only [ProfileMatches,DepMatches,CodeMatches,code]
    exact checked
  · rw [profile,code]; exact ok.adapter
  · rw [profile,code]; exact ok.dependency

theorem Enabled.same {id : Nat} (ok : Enabled s b id) (st : u.state = b.state) : Enabled s u id := by
  have stor : u.getStor = b.getStor := by
    funext a
    show (u.state.get a).stor = (b.state.get a).stor
    rw [st]
  have code : u.getCode = b.getCode := by
    funext a
    unfold Devm.getCode Devm.getAcct
    rw [st]
  have w : words s u = words s b := funext (sto_of_stor (congrFun stor) s.currentTarget)
  refine ok.of_reads ⟨?_,?_⟩ ?_ code
  · rw [sto_of_stor (congrFun stor),sto_of_stor (congrFun stor)]
    exact ok.gate.admitted
  · rw [sto_of_stor (congrFun stor)]
    exact ok.gate.unretired
  · unfold evmProfile; rw [w]

end Blanc.Lift.FlatSafeOwner.Live
