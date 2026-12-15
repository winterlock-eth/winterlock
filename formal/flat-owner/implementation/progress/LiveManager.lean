import FlatV.LiveRow
import FlatV.LiveActive
import FlatV.LiveRights

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {δ : Nat} {s : Sevm} {b : Devm} {z f n G : Nat} {M : Mem}
    {tag : B256} {S : List B256}

/-- A live row with the management bit and a present, admitted profile
passes the same check both before and after the operation. -/
theorem manager (fork : CoveredFork s.benvStat.fork) (room : Room M f (1152+n))
    (size : 96 ≤ M.size) (near : f ≤ M.size+32) (high : f+1152 ≤ 81920)
    (al : M.size%32=0) (fits : M.size < 2^256) (af : (f+δ)%32=0) (small : δ<32)
    (mgr : CanManage s b z) (stack : S.length ≤ 36) (gas : 75000 ≤ G) :
    ∃ c m g, G ≤ g+75000 ∧ c.state = b.state ∧ m.size = max M.size (f+832+δ) ∧
      Room m (f+832) n ∧ Keeps M m f ∧ SFunc.RunExact prog s (St b (Nat.toB256 z :: tag :: S) M G)
        t_13a3_c90 (.returned (St c S m g)) := by
  have space : Room M f (320+(320+(320+(192+n)))) :=
    ⟨room.wf,room.free,room.low,by have := room.high; omega⟩
  obtain ⟨c,m,g,paid,st,sz,frame,keep,rows⟩ :=
    row_lookup (G := G-20) (tag := Nat.toB256 5037)
      (S := Nat.toB256 0 :: Nat.toB256 z :: tag :: S)
      fork space mgr.width mgr.era mgr.epoch size near (by omega) al af small (by wroom) (by omega)
  have alignment : m.size%32=0 := by omega
  have gate := mgr.enabled.same st
  obtain ⟨u,N,h,cost,state,sn,wn,kept,act⟩ :=
    active (δ := δ) (G := g-74) (tag := Nat.toB256 5067)
      (S := Nat.toB256 (f+320+128) :: Nat.toB256 z :: tag :: S)
      fork frame.room (by omega) (by omega) (by omega) alignment (by omega) (by omega) small
      gate.gate gate.checked gate.adapter gate.dependency (by wroom) (by omega)
  refine ⟨u,N,h-34,by omega,state.trans st,by omega,wn,keep.thenKeep kept (by omega),?_⟩
  have push := fork.rules_push0
  rw [show G = G-20+20 by omega]
  owalk 5
  refine rx_callRet rfl rows ?_
  rw [show g = g-74+74 by omega]
  refine rights frame (by omega) alignment mgr.bit stack act ?_
  rw [show h = h-34+34 by omega]
  exact manager_return stack

end Blanc.Lift.FlatSafeOwner.Live
