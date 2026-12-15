import FlatV.WotsChild

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G x : Nat} {tag : B256}
    {S : List B256} {o : Outcome}

private theorem multiply (hi : x ≤ 64) (stack : S.length ≤ 36) :
    SFunc.RunExact prog s (St b (Nat.toB256 24 :: Nat.toB256 x :: tag :: S) M (G+70))
      t_03ea_c15 (.returned (St b (Nat.toB256 (24*x) :: S) M G)) := by
  owalk 3
  refine rx_mul (v := Nat.toB256 (24*x)) (by rw [mul_eq,Nat.mul_comm]) (by wroom) ?_
  owalk 4
  refine rx_div (v := Nat.toB256 x) ?_ (by wroom) ?_
  · rw [div_eq _ _ (by decide),Nat.mod_eq_of_lt (by omega : 24*x < 2^256),
      Nat.mod_eq_of_lt (by decide : 24 < 2^256)]
    congr 1
    omega
  owalk 4
  refine rx_branchTo_succ (g := t_0267_c9) ?_ rfl ?_
  · simp only [B256.eqCheck,ite_true]
    decide
  owalk 5
  exact rx_ret

private theorem addHead (hi : x ≤ 1536) (stack : S.length ≤ 36) :
    SFunc.RunExact prog s (St b (Nat.toB256 1240 :: Nat.toB256 x :: tag :: S) M (G+54))
      t_0401_c16 (.returned (St b (Nat.toB256 (1240+x) :: S) M G)) := by
  owalk 9
  refine rx_branchTo_succ (g := t_0267_c9) (by onorm; omega) rfl ?_
  owalk 5
  rw [add_eq,Nat.add_comm x 1240]
  exact rx_ret

theorem bounds (fork : CoveredFork s.benvStat.fork) (v : Valid s) (room : S.length ≤ 8)
    (tail : SFunc.RunExact prog s (St b (Nat.toB256 0 :: (args s ++ S)) M G) t_00e8_c5 o) :
    SFunc.RunExact prog s (St b (args s ++ S) M (G+339)) t_0081_c12 o := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have high := v.height
  have low := v.positive
  have index := v.index64
  have hmask : cdw s 164 % 256 = cdw s 164 := Nat.mod_eq_of_lt (by omega)
  have imask : cdw s 132 % 18446744073709551616 = cdw s 132 := Nat.mod_eq_of_lt index
  simp only [args,List.cons_append,List.nil_append]
  owalk 7
  refine rx_btz (by rw [v.params]; decide) ?_
  owalk 4
  refine rx_iszero (v := 0) (by onorm; omega) (by wroom) ?_
  owalk 3
  refine rx_btz rfl ?_
  owalk 5
  refine rx_gt (v := 0) (by onorm; rw [FlatSafeOwner.mask8,hmask]; omega) (by wroom) ?_
  owalk 3
  refine rx_btz rfl ?_
  owalk 9
  refine rx_iszero (v := 0) ?_ (by wroom) ?_
  · onorm
    rw [Nat.div_eq_of_lt v.limit]
  owalk 3
  refine rx_btz rfl ?_
  owalk 5
  onorm
  owalk 2
  refine rx_callRet rfl (multiply high (by wroom)) ?_
  owalk 5
  refine rx_callRet rfl (addHead (by omega) (by wroom)) ?_
  owalk 7
  refine rx_bs ?_ tail
  rw [v.length]
  simp only [B256.eqCheck,ite_true]
  decide

end Blanc.Lift.D6Profile.Live
