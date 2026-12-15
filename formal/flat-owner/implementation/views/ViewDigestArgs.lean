import FlatV.UpdateEntry
import FlatV.CatalogEntry

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem lengthCheck {n : Nat} (lo : n+4 ≤ s.data.length)
    (hi : s.data.length < 2^255) (small : n < 2^255) :
    B256.sltCheck (Nat.toB256 s.data.length - Nat.toB256 4) (Nat.toB256 n) = 0 := by
  unfold B256.sltCheck
  apply ite_eq_right
  rw [B256.slt_iff (by rw [toNat_toB256']; omega),sub_eq,toNat_toB256',toNat_toB256']
  omega

theorem retireArgs (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 4)
    (lo : 68 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (group : cdw s 36 < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+214))
      t_2c85_c69 (.returned (St b (Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 7
  refine rx_slt (lengthCheck (n:=64) lo hi (by decide)) (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (Live.arg128 (by wroom) (by decide) actor) ?_
  owalk 8
  refine rx_callRet rfl (Live.arg64 (by wroom) (by decide) group) ?_
  owalk 8
  exact rx_ret

theorem configureArgs (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 4)
    (lo : 100 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (flag : cdw s 68 ≤ 1) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+232))
      t_2ea3_c62 (.returned (St b (Nat.toB256 (cdw s 68) :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 8
  refine rx_slt (lengthCheck (n:=96) lo hi (by decide)) (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (Live.arg128 (by wroom) (by decide) actor) ?_
  owalk 7
  rw [show Nat.toB256 4 + Bytes.toB256 [32] = Nat.toB256 36 from rfl,
    dataWord_eq,Nat.mod_eq_of_lt (by decide : 36 < 2^256)]
  owalk 9
  rw [show Nat.toB256 4 + Bytes.toB256 [64] = Nat.toB256 68 from rfl,
    dataWord_eq,Nat.mod_eq_of_lt (by decide : 68 < 2^256)]
  refine rx_callRet rfl (Catalog.boolean (by wroom) flag) ?_
  owalk 10
  exact rx_ret

theorem resetArgs (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 4)
    (lo : 196 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (flag : cdw s 164 ≤ 1) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+300))
      t_2da9_c67 (.returned (St b (Nat.toB256 (cdw s 164) :: Nat.toB256 36 ::
        Nat.toB256 (cdw s 4) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 8
  refine rx_slt (lengthCheck (n:=192) lo hi (by decide)) (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (Live.arg128 (by wroom) (by decide) actor) ?_
  owalk 9
  refine rx_callRet rfl (Recover.tuple128 fork (by wroom) (by omega) hi) ?_
  owalk 10
  rw [show Nat.toB256 4 + Bytes.toB256 [160] = Nat.toB256 164 from rfl,
    dataWord_eq,Nat.mod_eq_of_lt (by decide : 164 < 2^256)]
  refine rx_callRet rfl (Catalog.boolean (by wroom) flag) ?_
  owalk 10
  exact rx_ret

theorem editArgs (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 4)
    (lo : 292 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (target : cdw s 36 < 2^128) (flag : cdw s 260 ≤ 1) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+384))
      t_2f46_c58 (.returned (St b (Nat.toB256 (cdw s 260) :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 9
  refine rx_slt (lengthCheck (n:=288) lo hi (by decide)) (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (Live.arg128 (by wroom) (by decide) actor) ?_
  owalk 8
  refine rx_callRet rfl (Live.arg128 (by wroom) (by decide) target) ?_
  owalk 9
  refine rx_callRet rfl (Update.tuple192 fork (by wroom) (by omega) hi) ?_
  owalk 10
  rw [show Nat.toB256 4 + Bytes.toB256 [1, 0] = Nat.toB256 260 from rfl,
    dataWord_eq,Nat.mod_eq_of_lt (by decide : 260 < 2^256)]
  refine rx_callRet rfl (Catalog.boolean (by wroom) flag) ?_
  owalk 10
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Views
