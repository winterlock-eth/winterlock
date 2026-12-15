import FlatV.WotsChild
import FlatV.LiveDecode

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G n i j : Nat} {tag : B256}
    {S : List B256} {o : Outcome}

theorem slice (fork : CoveredFork s.benvStat.fork) (le : i ≤ j) (fits : j ≤ n)
    (bound : n ≤ 32768) (stack : S.length ≤ 36) :
    SFunc.RunExact prog s (St b (Nat.toB256 260 :: Nat.toB256 n ::
      Nat.toB256 i :: Nat.toB256 j :: tag :: S) M (G+95)) t_0414_c17
      (.returned (St b (Nat.toB256 (j-i) :: Nat.toB256 (i+260) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 8
  refine rx_bs (by onorm; omega) ?_
  owalk 6
  refine rx_bs (by onorm; omega) ?_
  owalk 12
  rw [Nat.toB256_sub_toB256 le (by omega),add_eq]
  exact rx_ret

private theorem readKey (fork : CoveredFork s.benvStat.fork) (v : Valid s) (room : S.length ≤ 30) :
    SFunc.RunExact prog s (St b (Nat.toB256 260 :: Nat.toB256 324 :: tag :: S) M (G+120))
      t_037b_c13 (.returned (St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 7
  refine rx_slt rfl (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 9
  onorm
  owalk 2
  refine rx_and (v := Nat.toB256 (cdw s 292)) ?_ (by wroom) ?_
  · change Nat.toB256 (cdw s 292) &&& Nat.toB256 (2^128-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (cdw_lt ..),Nat.mod_eq_of_lt (by decide : 2^128-1 < 2^256),
      and_low_mask,Nat.mod_eq_of_lt v.seed]
  owalk 3
  refine rx_bs (by simp [B256.eqCheck]; decide) ?_
  owalk 10
  exact rx_ret

theorem read (fork : CoveredFork s.benvStat.fork) (v : Valid s) (room : S.length ≤ 8)
    (tail : SFunc.RunExact prog s (St b (0 :: Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 0 :: (args s ++ S)) M G) t_013e_c6 o) :
    SFunc.RunExact prog s (St b (Nat.toB256 0 :: (args s ++ S)) M (G+350)) t_00e8_c5 o := by
  have push := fork.rules_push0
  have hi := v.height
  have len := v.length
  have nz := v.nonzero
  have al := v.aligned
  have word := cdw_lt s 260
  simp only [args,List.cons_append,List.nil_append]
  owalk 9
  refine rx_callRet rfl (slice (i:=0) (j:=64) fork (by decide) (by omega) (by omega) (by wroom)) ?_
  owalk 8
  refine rx_callRet rfl (readKey fork v (by wroom)) ?_
  owalk 7
  refine rx_iszero (v := 0) (by onorm; omega) (by wroom) ?_
  owalk 2
  refine rx_btz rfl ?_
  owalk 3
  refine rx_and (v := Nat.toB256 (cdw s 260)) ?_ (by wroom) ?_
  · change Nat.toB256 (cdw s 260) &&& Nat.toB256 ((2^192-1)*2^64) = _
    rw [and_eq,Nat.mod_eq_of_lt word,Nat.mod_eq_of_lt (by decide : (2^192-1)*2^64 < 2^256),
      and_mask,Nat.mod_eq_of_lt (by omega : cdw s 260 / 2^64 < 2^192)]
    congr 1
    omega
  owalk 2
  simp only [B256.eqCheck,ite_true]
  owalk 4
  exact rx_btz (by decide) tail

end Blanc.Lift.D6Profile.Live
