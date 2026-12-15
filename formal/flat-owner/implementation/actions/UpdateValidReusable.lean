import FlatV.UpdateOpeningRotate
import FlatV.EnrollmentValid

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256}
    {S : List B256}

private theorem firstZero (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 24)
    (first : cdw s 164 = 0) :
    SFunc.RunExact prog s (St b (Nat.toB256 164 :: Nat.toB256 196 :: tag :: S) M (G+125))
      t_2cb6_c71 (.returned (St b (Nat.toB256 0 :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v := 0) (by decide) (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (arg64 (off := 164) (by wroom) (by decide) (by omega)) ?_
  rw [first]
  owalk 6
  exact rx_ret

theorem reusable (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 15)
    (enroll : ReusableEnrollment s 68) (mask : cdw s 228 < 256) (gas : 3000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 68 :: tag :: S) M G) t_1e97_c34 (Permitted b G M S) := by
  have push := fork.rules_push0
  change cdw s 196 = 0 ∧ cdw s 164 = 0 ∧ (cdw s 228 &&& 33 ≠ 0 → cdw s 132 = 0) at enroll
  obtain ⟨depth,first,scope⟩ := enroll
  fpay 1500
  fwalk 9
  fby rx_callRet rfl (uint8 (off := 196) fork (by wroom) (by decide) (by omega))
  fwalk 7
  fby rx_btz (by rw [depth]; decide)
  fwalk 9
  fby rx_callRet rfl (firstZero fork (by wroom) first)
  fwalk 8
  fby rx_btz (by decide)
  fwalk 10
  fby rx_callRet rfl (uint8 (off := 228) fork (by wroom) (by decide) mask)
  fwalk 10
  have bound : cdw s 228 &&& 33 ≤ 33 := Nat.and_le_right
  by_cases zero : cdw s 228 &&& 33 = 0
  · fby rx_branchTo_succ (j := 37) (g := t_1e5d_c37) (by onorm; rw [mask8]; omega) rfl
    fwalk 3
    fby rx_branchTo_succ (j := 38) (g := t_1e94_c38) (by onorm; rw [mask8]; omega) rfl
    fwalk 2
    refine ⟨_,?_,rx_ret⟩
    refine ⟨_,?_,rfl⟩
    omega
  fby rx_btz (by onorm; rw [mask8]; omega)
  fwalk 10
  have global := scope zero
  fby rx_callRet rfl (uint160 (off := 132) fork (by wroom) (by decide) (by omega))
  fwalk 5
  fby rx_branchTo_succ (j := 38) (g := t_1e94_c38) (by rw [global]; decide) rfl
  fwalk 2
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,?_,rfl⟩
  omega

end Blanc.Lift.FlatSafeOwner.Live.Update
