import FlatV.SignProof
import FlatV.LiveDecode

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem diff {a b : Nat} (lo : b ≤ a) (hi : a < 2^256) :
    Nat.toB256 a - Nat.toB256 b = Nat.toB256 (a-b) := by
  onorm
  rw [← toB256_mod]
  congr 1
  omega

theorem cut {ptr len a z : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 64) (lo : a ≤ z) (hi : z ≤ len) (bound : len < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 ptr :: Nat.toB256 len :: Nat.toB256 a ::
      Nat.toB256 z :: tag :: S) M (G+95)) t_34db_c109
      (.returned (St b (Nat.toB256 (z-a) :: Nat.toB256 (ptr+a) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 8
  refine rx_bs ?_ ?_
  · onorm; omega
  owalk 6
  refine rx_bs ?_ ?_
  · onorm; omega
  owalk 12
  rw [diff lo (by omega),B256.add_comm (xs := Nat.toB256 a),add_eq]
  exact rx_ret

theorem plus {x y : Nat} (room : S.length ≤ 64) (fits : x+y < 2^256) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: Nat.toB256 y :: tag :: S) M (G+54))
      t_353e_c111 (.returned (St b (Nat.toB256 (x+y) :: S) M G)) := by
  owalk 9
  refine rx_branchTo_succ (g := t_082b_c6) ?_ rfl ?_
  · onorm; omega
  owalk 5
  rw [B256.add_comm (xs := Nat.toB256 y),add_eq]
  exact rx_ret

theorem minus {x y : Nat} (room : S.length ≤ 64) (lo : y ≤ x) (hi : x < 2^256) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: Nat.toB256 y :: tag :: S) M (G+54))
      t_37de_c108 (.returned (St b (Nat.toB256 (x-y) :: S) M G)) := by
  owalk 9
  refine rx_branchTo_succ (g := t_082b_c6) ?_ rfl ?_
  · rw [diff lo hi]
    onorm; omega
  owalk 5
  rw [diff lo hi]
  exact rx_ret

theorem word {ptr : Nat} (room : S.length ≤ 64) (hi : ptr < 2^256) :
    SFunc.RunExact prog s (St b (Nat.toB256 ptr :: Nat.toB256 32 :: tag :: S) M (G+51))
      t_3502_c110 (.returned (St b (Nat.toB256 (cdw s ptr) :: S) M G)) := by
  owalk 8
  refine rx_branchTo_succ (g := t_082b_c6) (by decide) rfl ?_
  owalk 5
  rw [dataWord_eq,Nat.mod_eq_of_lt hi]
  exact rx_ret

private theorem narrow {n bits : Nat} (bound : n < 2^bits) (hi : bits < 256) :
    (Nat.toB256 n &&& Nat.toB256 (2^bits-1)) = Nat.toB256 n := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
  rw [and_eq,Nat.mod_eq_of_lt (by omega : n < 2^256),
    Nat.mod_eq_of_lt (by omega : 2^bits-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt bound]

theorem rowWord {off : Nat}
    (room : S.length ≤ 64) (lo : off < 2^256) (width : cdw s off < 2^128) :
    SFunc.RunExact prog s (St b (Nat.toB256 off :: tag :: S) M (G+52)) t_286f_c114
      (.returned (St b (Nat.toB256 (cdw s off) :: S) M G)) := by
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt lo]
  owalk 2
  refine rx_and (narrow width (by decide)) (by wroom) ?_
  owalk 3
  refine rx_branchTo_succ (g := t_0a2d_c8) (by simp [B256.eqCheck]; decide) rfl ?_
  owalk 4
  exact rx_ret

theorem byte {off : Nat}
    (room : S.length ≤ 64) (lo : off < 2^256) (width : cdw s off < 256) :
    SFunc.RunExact prog s (St b (Nat.toB256 off :: tag :: S) M (G+52)) t_2a9f_c133
      (.returned (St b (Nat.toB256 (cdw s off) :: S) M G)) := by
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt lo]
  owalk 6
  refine rx_branchTo_succ (g := t_0a2d_c8) ?_ rfl ?_
  · onorm; decide
  owalk 4
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Vote
