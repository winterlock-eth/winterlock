import FlatV.UpdateEntry
import FlatV.LiveManager

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b : Devm} {M : Mem} {f G pad : Nat} {tag x y : B256}
    {S : List B256}

/-- The final manager call and return are shared by all edits. -/
theorem finish (fork : CoveredFork s.benvStat.fork)
    (room : Room M f managerSpace) (lo : f ≤ M.size) (high : f+1152 ≤ 81920)
    (al : M.size%32=0) (bound : M.size < 2^256) (af : (f+pad)%32=0) (small : pad<32)
    (mgr : CanManage s b (cdw s 324)) (stack : S.length ≤ 2) (gas : 76000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+76000 ∧ SFunc.RunExact prog s
      (St b (x :: y :: (args s ++ tag :: S)) M G) t_0fa5_c16 (.returned (St u S m g)) := by
  have low := room.low
  obtain ⟨u,m,g,cost,_,_,_,_,run⟩ :=
    manager (G:=G-18) (n:=0) (tag:=Nat.toB256 4014) (S:=x :: y :: (args s ++ tag :: S))
      fork room (by omega) (by omega) high al bound af small mgr
      (by simp only [args,List.length_cons,List.length_append,List.length_nil]; omega) (by omega)
  refine ⟨u,m,g-29,by omega,?_⟩
  simp only [args,List.cons_append,List.nil_append] at run ⊢
  rw [show G = G-18+18 by omega]
  owalk 4
  refine rx_callRet rfl run ?_
  rw [show g = g-29+29 by omega]
  owalk 11
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Update
