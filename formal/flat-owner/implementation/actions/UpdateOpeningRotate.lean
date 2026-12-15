import FlatV.UpdateOpeningArg

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G rights scope start : Nat} {tag empty : B256}
    {S : List B256}

def Permitted (b : Devm) (start : Nat) (M : Mem) (S : List B256) (o : Outcome) : Prop :=
  ∃ g, start ≤ g+3000 ∧ o = .returned (St b S M g)

theorem rotate (fork : CoveredFork s.benvStat.fork) (size : 768 ≤ M.size)
    (aligned : M.size%32=0) (stack : S.length ≤ 14)
    (r : mword M 736 = Nat.toB256 rights) (a : mword M 640 = Nat.toB256 scope)
    (bit : rights &&& 2 ≠ 0) (sameR : cdw s 228 = rights) (sameA : cdw s 132 = scope)
    (hr : rights < 256) (ha : scope < 2^160) (gas : 1600 ≤ G) (spent : start ≤ G+1400) :
    Reaches prog s (St b (empty :: Nat.toB256 68 :: Nat.toB256 576 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_1b14_c123 (Permitted b start M S) := by
  subst rights scope
  fpay 1200
  fwalk 3
  fby rx_mloadN (i' := 736) rfl rfl aligned size r (by wroom)
  fwalk 5
  fby rx_btz (by onorm; rw [Nat.and_comm]; have h : cdw s 228 &&& 2 ≤ 2 := Nat.and_le_right; omega)
  fwalk 9
  fby rx_callRet rfl (uint8 (off := 228) fork (by wroom) (by decide) hr)
  fwalk 6
  fby rx_mloadN (i' := 736) rfl rfl aligned size r (by wroom)
  fwalk 7
  fby rx_btz (by onorm)
  fwalk 9
  fby rx_callRet rfl (uint160 (off := 132) fork (by wroom) (by decide) ha)
  fwalk 6
  fby rx_mloadN (i' := 640) rfl rfl aligned (by omega) a (by wroom)
  fwalk 7
  fby rx_bs (by onorm; decide)
  fwalk 2
  fby rx_jump (j := 22) (g := t_1593_c22) rfl
  fwalk 6
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,?_,rfl⟩
  omega

end Blanc.Lift.FlatSafeOwner.Live.Update
