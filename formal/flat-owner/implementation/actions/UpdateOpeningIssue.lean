import FlatV.UpdateOpeningRotate

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b : Devm} {M : Mem} {G rights scope start : Nat} {tag : B256}
    {S : List B256}

theorem issue (fork : CoveredFork s.benvStat.fork) (size : 768 ≤ M.size)
    (aligned : M.size%32=0) (stack : S.length ≤ 14)
    (r : mword M 736 = Nat.toB256 rights) (a : mword M 640 = Nat.toB256 scope)
    (group : cdw s 4 / 2^64 = cdw s 36 / 2^64)
    (tree : cdw s 196 ≠ 0) (depth : cdw s 196 < 256)
    (rightsOk : rights &&& 12 = 12) (scopeOk : scope = 0 ∨ cdw s 132 = scope)
    (hr : rights < 256) (ha : scope < 2^160) (gas : 1600 ≤ G) (spent : start ≤ G+1400) :
    Reaches prog s (St b ((Nat.toB256 0 =? 0) :: Nat.toB256 68 :: Nat.toB256 576 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_1bd5_c123 (Permitted b start M S) := by
  have shift := fork.rules_shifts
  fpay 1200
  fwalk 17
  fby rx_btz (by onorm; rw [mask64]; omega)
  fwalk 6
  fby rx_btz (by decide)
  fwalk 9
  fby rx_callRet rfl (uint8 (off := 196) fork (by wroom) (by decide) depth)
  fwalk 7
  fby rx_btz (by onorm; rw [mask8]; omega)
  fwalk 4
  fby rx_mloadN (i' := 736) rfl rfl aligned size r (by wroom)
  fwalk 9
  fby rx_btz (by onorm; rw [Nat.and_comm]; omega)
  fwalk 4
  fby rx_mloadN (i' := 640) rfl rfl aligned (by omega) a (by wroom)
  fwalk 7
  by_cases zero : scope = 0
  · subst scope
    fby rx_branchTo_succ (j := 32) (g := t_1c91_c32) (by decide) rfl
    fwalk 3
    fby rx_branchTo_succ (j := 22) (g := t_1593_c22) (by decide) rfl
    fwalk 6
    refine ⟨_,?_,rx_ret⟩
    refine ⟨_,?_,rfl⟩
    omega
  have same := scopeOk.resolve_left zero
  subst scope
  fby rx_btz (by onorm; rw [Nat.and_comm,and_160]; omega)
  fwalk 9
  fby rx_callRet rfl (uint160 (off := 132) fork (by wroom) (by decide) ha)
  fwalk 6
  fby rx_mloadN (i' := 640) rfl rfl aligned (by omega) a (by wroom)
  fwalk 7
  fby rx_branchTo_succ (j := 22) (g := t_1593_c22) (by onorm; decide) rfl
  fwalk 6
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,?_,rfl⟩
  omega

end Blanc.Lift.FlatSafeOwner.Live.Update
