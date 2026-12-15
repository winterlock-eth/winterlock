import FlatV.LiveDecode
import FlatV.LiveEntry
import FlatV.D6Input
import FlatV.PackedProof

namespace Blanc.Lift.LeanSphincsProfile
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}
    {p : Profile} {key md : Nat} {sig : Bytes}

private theorem height (room : S.length ≤ 32) (zero : cdw s 164 = 0) :
    SFunc.RunExact prog s (St b (Nat.toB256 164 :: tag :: S) M (G+52)) t_00c5_c4
      (.returned (St b (Nat.toB256 0 :: S) M G)) := by
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 164 < 2^256),zero]
  owalk 6
  refine rx_bs (by decide) ?_
  owalk 4
  exact rx_ret

private theorem proofSlice (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 32) (len : cdw s 228 = 4660) :
    SFunc.RunExact prog s (St b (Nat.toB256 228 :: Nat.toB256 4932 :: tag :: S) M (G+141))
      t_00da_c5 (.returned (St b (Nat.toB256 4660 :: Nat.toB256 260 :: S) M G)) := by
  have push := fork.rules_push0
  owalk 7
  refine rx_slt (v := 1) (by decide) (by wroom) ?_
  ostep
  refine rx_bs (by decide) ?_
  owalk 4
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 228 < 2^256),len]
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 15
  refine rx_bs (by decide) ?_
  owalk 6
  exact rx_ret

theorem shuffle {fs : List SFunc} {a b1 c d e f g h i j k l m n : B256} :
    SFunc.RunExact fs s (St b (a :: b1 :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: n :: S) M (G+58))
      t_01bf_c2 (.returned (St b (a :: b1 :: f :: g :: h :: i :: j :: k :: S) M G)) := by
  refine rx_dest ?_
  refine rx_swap (S' := k :: b1 :: c :: d :: e :: f :: g :: h :: i :: j :: a :: l :: m :: n :: S) rfl ?_
  refine rx_swap (S' := n :: b1 :: c :: d :: e :: f :: g :: h :: i :: j :: a :: l :: m :: k :: S) rfl ?_
  refine rx_swap (S' := j :: b1 :: c :: d :: e :: f :: g :: h :: i :: n :: a :: l :: m :: k :: S) rfl ?_
  refine rx_swap (S' := m :: b1 :: c :: d :: e :: f :: g :: h :: i :: n :: a :: l :: j :: k :: S) rfl ?_
  refine rx_pop ?_
  refine rx_swap (S' := i :: c :: d :: e :: f :: g :: h :: b1 :: n :: a :: l :: j :: k :: S) rfl ?_
  refine rx_swap (S' := l :: c :: d :: e :: f :: g :: h :: b1 :: n :: a :: i :: j :: k :: S) rfl ?_
  refine rx_pop ?_
  refine rx_swap (S' := h :: d :: e :: f :: g :: c :: b1 :: n :: a :: i :: j :: k :: S) rfl ?_
  refine rx_swap (S' := a :: d :: e :: f :: g :: c :: b1 :: n :: h :: i :: j :: k :: S) rfl ?_
  refine rx_swap (S' := g :: d :: e :: f :: a :: c :: b1 :: n :: h :: i :: j :: k :: S) rfl ?_
  refine rx_swap (S' := n :: d :: e :: f :: a :: c :: b1 :: g :: h :: i :: j :: k :: S) rfl ?_
  refine rx_swap (S' := f :: d :: e :: n :: a :: c :: b1 :: g :: h :: i :: j :: k :: S) rfl ?_
  refine rx_swap (S' := b1 :: d :: e :: n :: a :: c :: f :: g :: h :: i :: j :: k :: S) rfl ?_
  refine rx_swap (S' := c :: d :: e :: n :: a :: b1 :: f :: g :: h :: i :: j :: k :: S) rfl ?_
  refine rx_pop ?_
  refine rx_pop ?_
  refine rx_pop ?_
  exact rx_ret

private theorem decode (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 10) (dep : cdw s 4 < 2^160) (idx : cdw s 132 = 0)
    (ht : cdw s 164 = 0) (off : cdw s 196 = 224) (len : cdw s 228 = 4660) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 4932 :: tag :: S) M (G+530))
      t_011f_c2 (.returned (St b (args s ++ S) M G)) := by
  have push := fork.rules_push0
  owalk 13
  refine rx_slt (v := 0) (by decide) (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 4 < 2^256)]
  owalk 2
  have mask : (Nat.toB256 (cdw s 4) &&& Nat.toB256 (2^160-1)) = Nat.toB256 (cdw s 4) := by
    rw [and_eq,Nat.mod_eq_of_lt (cdw_lt ..),Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
      and_low_mask,Nat.mod_eq_of_lt dep]
  refine rx_and mask (by wroom) ?_
  owalk 3
  refine rx_bs (by simp [B256.eqCheck]; decide) ?_
  owalk 25
  onorm
  rw [idx]
  owalk 6
  refine rx_bs (by decide) ?_
  owalk 8
  refine rx_callRet rfl (height (by wroom) ht) ?_
  owalk 7
  onorm
  rw [off]
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 7
  refine rx_callRet rfl (proofSlice fork (by wroom) len) ?_
  simp only [args,List.cons_append,List.nil_append,idx,ht,len]
  exact shuffle

/-- Dispatch and solc's typed decoder on a canonical reusable approval. -/
theorem dispatch {o : Outcome} (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (size : s.data.length = 4932) (c : D6Profile.Canonical s p key md 0 0 sig)
    (dep : p.dependency < 2^160) (len : sig.length = 4660)
    (tail : SFunc.RunExact prog s (St b (Nat.toB256 0 :: (args s ++
        [Nat.toB256 64,Nat.toB256 0x4cb63b89])) startMem G) t_0062_c6 o) :
    SFunc.RunExact prog s (St b [] Mem.empty (G+675)) t_0000_c0 o := by
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  owalk 2
  refine rx_mstoreN (n := 0) (c := 12) rfl rfl (by decide) rfl ?_
  owalk 4
  rw [value]
  refine rx_bs (by decide) ?_
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  rw [size]
  owalk 2
  refine rx_bz (by decide) ?_
  owalk 4
  onorm
  have sel := c.selector
  simp only [Nat.reducePow] at sel
  rw [sel]
  owalk 4
  refine rx_branchTo_succ (g := t_002d_c7) (by decide) rfl ?_
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  rw [size]
  owalk 2
  refine rx_callRet rfl (decode (S := [Nat.toB256 64,Nat.toB256 0x4cb63b89]) fork (by wroom) (by rw [c.dependency]; exact dep)
    c.index c.height c.offset (c.length.trans len)) ?_
  simp only [args,List.cons_append,List.nil_append]
  owalk 2
  refine rx_jump (g := t_0054_c3) rfl ?_
  owalk 3
  exact rx_jump rfl tail

end Blanc.Lift.LeanSphincsProfile
