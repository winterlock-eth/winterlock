import FlatV.UpdateOpeningRotate
import FlatV.EnrollmentValid

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256}
    {S : List B256}

theorem oneTime (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 15)
    (enroll : OneTimeEnrollment s 68) (gas : 3000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 68 :: tag :: S) M G) t_1de0_c34 (Permitted b G M S) := by
  have push := fork.rules_push0
  change 0 < cdw s 196 ∧ cdw s 196 ≤ 64 ∧ cdw s 228 = 8 ∧
    0 < cdw s 132 ∧ cdw s 132 < 2^160 at enroll
  obtain ⟨depth,depthMax,mask,scope,scopeMax⟩ := enroll
  fpay 1500
  fwalk 8
  fby rx_callRet rfl (uint8 (off := 196) fork (by wroom) (by decide) (by omega))
  fwalk 6
  fby rx_btz (by onorm; rw [mask8]; omega)
  fwalk 10
  fby rx_callRet rfl (uint8 (off := 196) fork (by wroom) (by decide) (by omega))
  fwalk 7
  fby rx_btz (by onorm; rw [mask8]; omega)
  fwalk 10
  fby rx_callRet rfl (uint8 (off := 228) fork (by wroom) (by decide) (by omega))
  fwalk 8
  fby rx_btz (by rw [mask]; decide)
  fwalk 10
  fby rx_callRet rfl (uint160 (off := 132) fork (by wroom) (by decide) scopeMax)
  fwalk 7
  fby rx_branchTo_succ (j := 38) (g := t_1e94_c38)
    (by onorm; rw [Nat.and_comm,and_160]; omega) rfl
  fwalk 2
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,?_,rfl⟩
  omega

end Blanc.Lift.FlatSafeOwner.Live.Update
