import FlatV.UpdateCopy
import FlatV.EditPermission

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G off : Nat} {tag : B256}
    {S : List B256}

theorem uint8 (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 24)
    (low : off+32 < 2^64) (width : cdw s off < 256) :
    SFunc.RunExact prog s (St b (Nat.toB256 off :: Nat.toB256 (off+32) :: tag :: S) M (G+125))
      t_3393_c106 (.returned (St b (Nat.toB256 (cdw s off) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 32)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (arg8 (by wroom) (by omega) width) ?_
  owalk 6
  exact rx_ret

theorem uint160 (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 24)
    (low : off+32 < 2^64) (width : cdw s off < 2^160) :
    SFunc.RunExact prog s (St b (Nat.toB256 off :: Nat.toB256 (off+32) :: tag :: S) M (G+119))
      t_3602_c105 (.returned (St b (Nat.toB256 (cdw s off) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 32)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 6
  rw [dataWord_eq,Nat.mod_eq_of_lt (by omega : off < 2^256)]
  refine rx_callRet rfl (Catalog.arg160 width (by wroom)) ?_
  owalk 6
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Update
