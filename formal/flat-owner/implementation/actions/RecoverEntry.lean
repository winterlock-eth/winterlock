import FlatV.ResetFront
import FlatV.LiveEntry

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The proof header and its bytes fit the calldata. The last bound is
the common adapter limit, stated on the raw calldata length word. -/
def SliceFits (s : Sevm) (field : Nat) :=
  field+32 ≤ s.data.length ∧ cdw s field < 2^64 ∧
  4+cdw s field+32 + cdw s (4+cdw s field) ≤ s.data.length ∧ cdw s (4+cdw s field) ≤ 32768

theorem SliceFits.cap {field : Nat} (fits : SliceFits s field) :
    (sliceLen s field).toNat ≤ 32768 := by
  obtain ⟨_,_,_,_⟩ := fits
  unfold sliceLen sliceWord
  rw [Nat.mod_eq_of_lt (by omega : 4+cdw s field < 2^256),toNat_toB256']
  omega

theorem readAt {field : Nat} (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 32)
    (fits : SliceFits s field) (hi : s.data.length < 2^64) :
    SFunc.RunExact prog s (St b ((Nat.toB256 4 + Nat.toB256 (cdw s field)) ::
      Nat.toB256 s.data.length :: tag :: S) M (G+141)) t_2a1e_c118
      (.returned (St b (sliceLen s field :: slicePtr s field :: S) M G)) := by
  have off := fits.2.1
  unfold sliceLen slicePtr sliceWord
  rw [Nat.mod_eq_of_lt (by omega : 4+cdw s field < 2^256),add_eq]
  exact readSlice fork room fits.2.2.1 hi

namespace Recover

theorem tuple128 (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 32)
    (lo : 164 ≤ s.data.length) (hi : s.data.length < 2^255) :
    SFunc.RunExact prog s (St b (Nat.toB256 36 :: Nat.toB256 s.data.length :: tag :: S)
        M (G+53)) t_2e75_c122 (.returned (St b (Nat.toB256 36 :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 128)
    omega
  owalk 2
  refine rx_branchTo_succ (g := t_2a0b_c52) (by decide) rfl ?_
  owalk 5
  exact rx_ret

theorem decode (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 16)
    (first : SliceFits s 164) (second : SliceFits s 196)
    (hi : s.data.length < 2^64) (actor : cdw s 4 < 2^128) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S)
      M (G+683)) t_2e85_c70 (.returned (St b (Reset.args s ++ S) M G)) := by
  have push := fork.rules_push0
  have head := second.1
  owalk 11
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 224)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (arg128 (by wroom) (by decide) actor) ?_
  owalk 9
  refine rx_callRet rfl (tuple128 fork (by wroom) (by omega) (by omega)) ?_
  owalk 7
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [160]) = Nat.toB256 (cdw s 164) by
    change Sevm.dataWord s (Nat.toB256 164) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 164 < 2^256)]]
  owalk 5
  refine rx_bs ?_ ?_
  · have := first.2.1; onorm; omega
  owalk 7
  refine rx_callRet rfl (readAt fork (by wroom) first hi) ?_
  owalk 11
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [192]) = Nat.toB256 (cdw s 196) by
    change Sevm.dataWord s (Nat.toB256 196) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 196 < 2^256)]]
  owalk 5
  refine rx_bs ?_ ?_
  · have := second.2.1; onorm; omega
  owalk 7
  refine rx_callRet rfl (readAt fork (by wroom) second hi) ?_
  owalk 17
  exact rx_ret

theorem entry (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Reset.selector)
    (first : SliceFits s 164) (second : SliceFits s 196)
    (hi : s.data.length < 2^64) (actor : cdw s 4 < 2^128)
    (gas : 1500 ≤ b.gasLeft)
    (main : ∀ G, b.gasLeft-1500 ≤ G → ∃ u N g,
      SFunc.RunExact prog s (St b (Reset.args s ++ [Nat.toB256 433,Nat.toB256 Reset.selector])
        startMem G) t_0aad_c71 (.returned (St u [Nat.toB256 Reset.selector] N (g+1)))) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  have head := second.1
  refine succeeds (k := 168) (c := 133) (f := t_0446_c168)
    image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ?_
  let G := b.gasLeft-925
  obtain ⟨u,N,g,run⟩ := main G (by unfold G; omega)
  refine ⟨St u [Nat.toB256 Reset.selector] N g,?_⟩
  rw [show b.gasLeft-(133+74) = G+718 by unfold G; omega]
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_callRet rfl (decode fork (by wroom) first second hi actor) ?_
  simp only [Reset.args,List.cons_append,List.nil_append]
  owalk 2
  refine rx_callRet rfl run ?_
  exact rx_dest rx_stop

end Recover
end Blanc.Lift.FlatSafeOwner.Live
