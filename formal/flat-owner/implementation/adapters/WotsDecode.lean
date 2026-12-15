import FlatV.LiveDecode
import FlatV.LiveEntry
import FlatV.D6Input
import FlatV.LsfDecode
import FlatV.D6Decode

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}
    {p : Profile} {key md idx ht : Nat} {sig : Bytes}

private theorem height (room : S.length ≤ 32) (bound : cdw s 164 < 2^8) :
    SFunc.RunExact prog s (St b (Nat.toB256 164 :: tag :: S) M (G+52)) t_026d_c20
      (.returned (St b (Nat.toB256 (cdw s 164) :: S) M G)) := by
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 164 < 2^256)]
  owalk 2
  refine rx_and (v := Nat.toB256 (cdw s 164)) ?_ (by wroom) ?_
  · change Nat.toB256 (cdw s 164) &&& Nat.toB256 (2^8-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (cdw_lt ..),Nat.mod_eq_of_lt (by decide : 2^8-1 < 2^256),
      and_low_mask,Nat.mod_eq_of_lt bound]
  owalk 3
  refine rx_bs (by simp [B256.eqCheck]; decide) ?_
  owalk 4
  exact rx_ret

private theorem proofSlice {pos : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 32) (fits : pos+32+cdw s pos ≤ s.data.length)
    (hi : s.data.length < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 pos :: Nat.toB256 s.data.length :: tag :: S)
      M (G+141)) t_0282_c21
      (.returned (St b (Nat.toB256 (cdw s pos) :: Nat.toB256 (pos+32) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 7
  refine rx_slt (v := 1) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_left
    apply (B256.slt_iff (by rw [toNat_toB256']; omega)).mpr
    right
    change (Nat.toB256 pos + Nat.toB256 31).toNat < _
    rw [add_eq,toNat_toB256',toNat_toB256']
    omega
  ostep
  refine rx_bs (by decide) ?_
  owalk 4
  rw [dataWord_eq,Nat.mod_eq_of_lt (by omega : pos < 2^256)]
  owalk 5
  refine rx_bs ?_ ?_
  · onorm; omega
  owalk 15
  refine rx_bs ?_ ?_
  · onorm; omega
  owalk 6
  rw [show Bytes.toB256 [32] = Nat.toB256 32 from rfl,add_eq]
  exact rx_ret

private theorem decode (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 10) (dep : cdw s 4 < 2^160) (index : cdw s 132 < 2^64)
    (heightBound : cdw s 164 < 256) (off : cdw s 196 = 224)
    (fits : 260 + cdw s 228 ≤ s.data.length) (hi : s.data.length < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+530))
      t_02c7_c11 (.returned (St b (args s ++ S) M G)) := by
  have push := fork.rules_push0
  owalk 13
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 224)
    omega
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
  owalk 2
  refine rx_and (v := Nat.toB256 (cdw s 132)) ?_ (by wroom) ?_
  · change Nat.toB256 (cdw s 132) &&& Nat.toB256 (2^64-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (cdw_lt ..),Nat.mod_eq_of_lt (by decide : 2^64-1 < 2^256),
      and_low_mask,Nat.mod_eq_of_lt index]
  owalk 3
  refine rx_bs (by simp [B256.eqCheck]; decide) ?_
  owalk 8
  refine rx_callRet rfl (height (by wroom) heightBound) ?_
  owalk 7
  onorm
  rw [off]
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 7
  refine rx_callRet rfl (proofSlice (pos := 228) fork (by wroom) fits hi) ?_
  simp only [args,List.cons_append,List.nil_append]
  exact LeanSphincsProfile.shuffle

/-- The selected D6 entry, including ABI width checks for nonzero index and height. -/
theorem dispatch {d : Devm} (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (hi : s.data.length < 2^64) (c : Canonical s p key md idx ht sig)
    (dep : p.dependency < 2^160) (index : idx < 2^64) (heightBound : ht ≤ 64)
    (tail : SFunc.RunExact prog s (St b (args s ++ [Nat.toB256 75,Nat.toB256 0x4cb63b89])
      startMem G) t_0081_c12 (.returned d)) {o : Outcome}
    (finish : SFunc.RunExact prog s d t_004b_c22 o) :
    SFunc.RunExact prog s (St b [] Mem.empty (G+661)) t_0000_c0 o := by
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  owalk 2
  refine rx_mstoreN (n := 0) (c := 12) rfl rfl (by decide) rfl ?_
  owalk 4
  rw [value]
  refine rx_bs (by decide) ?_
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_bz (by have := c.span; onorm; omega) ?_
  owalk 4
  onorm
  have sel := c.selector
  simp only [Nat.reducePow] at sel
  rw [sel]
  owalk 4
  refine rx_branchTo_succ (g := t_0038_c22) (by decide) rfl ?_
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_callRet rfl (decode (S := [Nat.toB256 75,Nat.toB256 0x4cb63b89])
    fork (by wroom) (by rw [c.dependency]; exact dep) (by rw [c.index]; exact index)
    (by rw [c.height]; omega) c.offset c.span hi) ?_
  simp only [args,List.cons_append,List.nil_append]
  owalk 2
  exact rx_callRet rfl tail finish

end Blanc.Lift.D6Profile.Live
