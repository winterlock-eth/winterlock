import FlatV.RecoverEntry
import FlatV.LiveEntry

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def args (s : Sevm) := [Nat.toB256 (cdw s 324),sliceLen s 292,slicePtr s 292,
  sliceLen s 260,slicePtr s 260,Nat.toB256 68,Nat.toB256 (cdw s 36),Nat.toB256 (cdw s 4)]

theorem tuple192 (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 32)
    (lo : 260 ≤ s.data.length) (hi : s.data.length < 2^255) :
    SFunc.RunExact prog s (St b (Nat.toB256 68 :: Nat.toB256 s.data.length :: tag :: S)
        M (G+53)) t_29fb_c120 (.returned (St b (Nat.toB256 68 :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 192)
    omega
  owalk 2
  refine rx_branchTo_succ (g := t_2a0b_c52) (by decide) rfl ?_
  owalk 5
  exact rx_ret

theorem decode (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 16)
    (head : 356 ≤ s.data.length) (first : SliceFits s 260) (second : SliceFits s 292)
    (hi : s.data.length < 2^64) (actor : cdw s 4 < 2^128)
    (target : cdw s 36 < 2^128) (sur : cdw s 324 < 2^128) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S)
      M (G+855)) t_2f5b_c64 (.returned (St b (args s ++ S) M G)) := by
  have push := fork.rules_push0
  owalk 13
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 352)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (arg128 (by wroom) (by decide) actor) ?_
  owalk 8
  refine rx_callRet rfl (arg128 (by wroom) (by decide) target) ?_
  owalk 9
  refine rx_callRet rfl (tuple192 fork (by wroom) (by omega) (by omega)) ?_
  owalk 7
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [1,0]) = Nat.toB256 (cdw s 260) by
    change Sevm.dataWord s (Nat.toB256 260) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 260 < 2^256)]]
  owalk 5
  refine rx_bs ?_ ?_
  · have := first.2.1; onorm; omega
  owalk 7
  refine rx_callRet rfl (readAt fork (by wroom) first hi) ?_
  owalk 11
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [1,32]) = Nat.toB256 (cdw s 292) by
    change Sevm.dataWord s (Nat.toB256 292) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 292 < 2^256)]]
  owalk 5
  refine rx_bs ?_ ?_
  · have := second.2.1; onorm; omega
  owalk 7
  refine rx_callRet rfl (readAt fork (by wroom) second hi) ?_
  owalk 13
  refine rx_callRet rfl (arg128 (by wroom) (by decide) sur) ?_
  owalk 14
  exact rx_ret

theorem entry (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Edit.selector)
    (head : 356 ≤ s.data.length) (first : SliceFits s 260) (second : SliceFits s 292)
    (hi : s.data.length < 2^64) (actor : cdw s 4 < 2^128)
    (target : cdw s 36 < 2^128) (sur : cdw s 324 < 2^128)
    (gas : 1500 ≤ b.gasLeft)
    (main : ∀ G, b.gasLeft-1500 ≤ G → ∃ u N g,
      SFunc.RunExact prog s (St b (args s ++ [Nat.toB256 433,Nat.toB256 Edit.selector])
        startMem G) t_0d96_c65 (.returned (St u [Nat.toB256 Edit.selector] N (g+1)))) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  refine succeeds (k := 164) (c := 111) (f := t_046c_c164)
    image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ?_
  let G := b.gasLeft-1075
  obtain ⟨u,N,g,run⟩ := main G (by unfold G; omega)
  refine ⟨St u [Nat.toB256 Edit.selector] N g,?_⟩
  rw [show b.gasLeft-(111+74) = G+890 by unfold G; omega]
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_callRet rfl (decode fork (by wroom) head first second hi actor target sur) ?_
  simp only [args,List.cons_append,List.nil_append]
  owalk 2
  refine rx_callRet rfl run ?_
  exact rx_dest rx_stop

end Blanc.Lift.FlatSafeOwner.Live.Update
