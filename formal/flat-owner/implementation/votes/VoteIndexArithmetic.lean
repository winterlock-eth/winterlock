import FlatV.SignProof
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G x y : Nat} {tag : B256} {S : List B256}

theorem decrement (lo : x ≠ 0) (hi : x ≤ 64) (stack : S.length ≤ 36) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: Nat.toB256 1 :: tag :: S) M (G+69))
      t_3977_c113 (.returned (St b (Nat.toB256 (x-1) :: S) M G)) := by
  owalk 14
  refine rx_branchTo_succ (g := t_0855_c7) ?_ rfl ?_
  · onorm
    simp only [mask8]
    omega
  owalk 5
  onorm
  have minus : Nat.toB256 (2^256+x-1) = Nat.toB256 (x-1) := by
    apply toB256_congr
    omega
  simp only [Nat.reducePow] at minus
  have small : x < 2^256 := by omega
  simp only [Nat.reducePow] at small
  simp only [Nat.mod_eq_of_lt small,mask8,Nat.mod_eq_of_lt (by omega : x < 256),minus]
  exact rx_ret

theorem subWord (lo : y ≤ x) (hi : x < 2^256) (stack : S.length ≤ 36) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: Nat.toB256 y :: tag :: S) M (G+54))
      t_394b_c109 (.returned (St b (Nat.toB256 (x-y) :: S) M G)) := by
  owalk 9
  refine rx_branchTo_succ (g := t_0855_c7) (by onorm; omega) rfl ?_
  owalk 5
  rw [Nat.toB256_sub_toB256 lo hi]
  exact rx_ret

theorem twice (hi : 2*x < 2^256) (stack : S.length ≤ 36) :
    SFunc.RunExact prog s (St b (Nat.toB256 2 :: Nat.toB256 x :: tag :: S) M (G+70))
      t_3990_c114 (.returned (St b (Nat.toB256 (2*x) :: S) M G)) := by
  owalk 3
  refine rx_mul (v := Nat.toB256 (2*x)) (by rw [mul_eq,Nat.mul_comm]) (by wroom) ?_
  owalk 4
  refine rx_div (v := Nat.toB256 x) ?_ (by wroom) ?_
  · rw [div_eq _ _ (by decide),Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by decide : 2<2^256)]
    congr 1
    omega
  owalk 4
  refine rx_branchTo_succ (g := t_0855_c7) ?_ rfl ?_
  · simp only [B256.eqCheck,ite_true]
    decide
  owalk 5
  exact rx_ret

theorem addWord (hi : x+y < 2^256) (stack : S.length ≤ 36) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: Nat.toB256 y :: tag :: S) M (G+54))
      t_36ab_c112 (.returned (St b (Nat.toB256 (x+y) :: S) M G)) := by
  owalk 9
  refine rx_branchTo_succ (g := t_0855_c7) (by onorm; omega) rfl ?_
  owalk 5
  rw [add_eq,Nat.add_comm y x]
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Vote
