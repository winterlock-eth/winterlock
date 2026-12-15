import FlatV.SignProof
import FlatV.LiveDecode
import FlatV.LiveDispatch

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Contract between the two public entry points and their shared validator. -/
def Validates (s : Sevm) (b : Devm) : Prop :=
  ∀ (M : Mem) G (tag : B256) (S : List B256), Mem.Wf M → mword M 64 = Nat.toB256 128 →
    M.size % 32 = 0 → 96 ≤ M.size → M.size ≤ 256 → S.length ≤ 7 →
    b.gasLeft ≤ G+10000 → G ≤ b.gasLeft → ∃ (u : Devm) (N : Mem) (g j : Nat), Room N j 32 ∧ j ≤ N.size ∧
      N.size ≤ 50000 ∧ N.size%32=0 ∧ 1000 ≤ g ∧ SFunc.RunExact prog s (St b
        (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.asked s) ::
          tag :: S) M G) t_165b_c130 (.returned (St u S N g))

theorem unpack32 (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 4)
    (hi : s.data.length < 2^64) (off : cdw s 36 = 64)
    (span : Sign.pos s + Sign.size s ≤ s.data.length) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S)
        M (G+292)) t_2ae9_c78 (.returned (St b
        (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 (cdw s 4) :: S) M G)) := by
  have push := fork.rules_push0
  have pos : Sign.pos s = 100 := by unfold Sign.pos slicePtr sliceWord; rw [off]; rfl
  have len : Sign.size s = cdw s 68 := by
    unfold Sign.size sliceLen sliceWord
    rw [off,toNat_toB256']
    exact Nat.mod_eq_of_lt (cdw_lt s 68)
  rw [pos,len] at span ⊢
  owalk 8
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 64)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 9
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [32]) = Nat.toB256 64 by
    change Sevm.dataWord s (Nat.toB256 36) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 36 < 2^256),off]]
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 7
  refine rx_callRet rfl (readSlice (pos := 68) fork (by wroom) span hi) ?_
  owalk 12
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 4 < 2^256)]
  exact rx_ret

theorem unpack66 (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 4)
    (hi : s.data.length < 2^64) (first : cdw s 4 = 64) (off : cdw s 36 = 192)
    (plen : cdw s 68 = 66) (span : Sign.pos s + Sign.size s ≤ s.data.length) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S)
        M (G+495)) t_2b31_c80 (.returned (St b
        (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 66 ::
         Nat.toB256 100 :: S) M G)) := by
  have push := fork.rules_push0
  have pos : Sign.pos s = 228 := by unfold Sign.pos slicePtr sliceWord; rw [off]; rfl
  have len : Sign.size s = cdw s 196 := by
    unfold Sign.size sliceLen sliceWord
    rw [off,toNat_toB256']
    exact Nat.mod_eq_of_lt (cdw_lt s 196)
  rw [pos,len] at span ⊢
  owalk 9
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 64)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 4 < 2^256),first]
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 7
  refine rx_callRet rfl (readSlice (pos := 68) fork (by wroom) (by omega) hi) ?_
  rw [plen]
  owalk 11
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [32]) = Nat.toB256 192 by
    change Sevm.dataWord s (Nat.toB256 36) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 36 < 2^256),off]]
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 7
  refine rx_callRet rfl (readSlice (pos := 196) fork (by wroom) span hi) ?_
  owalk 11
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Vote
