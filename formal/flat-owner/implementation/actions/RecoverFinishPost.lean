import FlatV.LiveManager
import FlatV.LiveDecode
import FlatV.ResetFront

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag : B256} {S : List B256}

private theorem heir (fork : CoveredFork s.benvStat.fork)
    (row : cdw s 68 < 2^128) (stack : S.length ≤ 20) :
    SFunc.RunExact prog s (St b (Nat.toB256 68 :: Nat.toB256 100 :: tag :: S) M (G+125))
      t_2bae_c73 (.returned (St b (Nat.toB256 (cdw s 68) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v:=0) (by decide +kernel) (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (arg128 (off:=68) (by wroom) (by decide) row) ?_
  owalk 6
  exact rx_ret

theorem finishPost (fork : CoveredFork s.benvStat.fork) (room : Room M f managerSpace)
    (size : M.size=f+192+24) (af : (f+24)%32=0) (high : f+1152 ≤ 81920)
    (mgr : CanManage s b (cdw s 68)) (stack : S.length ≤ 2) (gas : 80000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+80000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G)
        t_0c38_c93 (.returned (St u S m g)) := by
  obtain ⟨u,m,g,cost,_,_,_,_,run⟩ :=
    manager (tag:=Nat.toB256 3152) (S:=Nat.toB256 448 :: (Reset.args s ++ tag :: S))
      (G:=G-173) (n:=0) fork room (by omega) (by omega) high (by omega) (by omega) af
      (by decide) mgr (by simp only [Reset.args,List.length_append,List.length_cons,List.length_nil]; omega)
      (by omega)
  refine ⟨u,m,g-23,by omega,?_⟩
  rw [show G = G-173+125+12+36 by omega]
  simp only [Reset.args,List.cons_append,List.nil_append]
  owalk 10
  refine rx_callRet rfl (heir fork mgr.width (by wroom)) ?_
  owalk 2
  refine rx_callRet rfl run ?_
  simp only [Reset.args,List.cons_append,List.nil_append]
  rw [show g=g-23+23 by omega,Nat.add_sub_cancel]
  owalk 8
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Recover
