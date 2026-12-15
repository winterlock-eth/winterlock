import FlatV.ConfigProof
import FlatV.LiveEntry

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The static profile tuple occupies the six words beginning at byte 36. -/
theorem tuple192 (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 32)
    (lo : 228 ≤ s.data.length) (hi : s.data.length < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 36 :: Nat.toB256 s.data.length :: tag :: S)
        M (G+53)) t_288e_c118 (.returned (St b (Nat.toB256 36 :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 192)
    omega
  owalk 2
  refine rx_branchTo_succ (g := t_289e_c51) (by decide) rfl ?_
  owalk 5
  exact rx_ret

theorem boolean {x : Nat} (stack : S.length ≤ 32) (flag : x ≤ 1) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: tag :: S) M (G+40))
      t_28a4_c119 (.returned (St b S M G)) := by
  owalk 7
  refine rx_branchTo_succ (g := t_1e94_c38) ?_ rfl ?_
  · have both : x = 0 ∨ x = 1 := by omega
    rcases both with rfl | rfl <;> decide
  owalk 2
  exact rx_ret

theorem decode (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 16)
    (off : cdw s 260 = 320) (fits : 356 + cdw s 324 ≤ s.data.length)
    (hi : s.data.length < 2^64) (actor : cdw s 4 < 2^128)
    (flag : cdw s 228 ≤ 1) (sur : cdw s 292 < 2^128) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S)
      M (G+615)) t_28f6_c83 (.returned (St b (Config.args s ++ S) M G)) := by
  have push := fork.rules_push0
  owalk 11
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 320)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (arg128 (by wroom) (by decide) actor) ?_
  owalk 9
  refine rx_callRet rfl (tuple192 fork (by wroom) (by omega) hi) ?_
  owalk 7
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [224]) = Nat.toB256 (cdw s 228) by
    change Sevm.dataWord s (Nat.toB256 228) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 228 < 2^256)]]
  owalk 3
  refine rx_callRet rfl (boolean (by wroom) flag) ?_
  owalk 7
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [1,0]) = Nat.toB256 320 by
    change Sevm.dataWord s (Nat.toB256 260) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 260 < 2^256),off]]
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 7
  refine rx_callRet rfl (readSlice (pos := 324) fork (by wroom) fits hi) ?_
  owalk 13
  refine rx_callRet rfl (arg128 (by wroom) (by decide) sur) ?_
  owalk 11
  unfold Config.args sliceLen slicePtr sliceWord
  rw [off]
  exact rx_ret

/-- Dispatch, profile bounds, proof slicing, canonical boolean and final STOP.
The callback receives the six decoded arguments and the two return words. -/
theorem entry (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Config.selector) (off : cdw s 260 = 320)
    (fits : 356 + cdw s 324 ≤ s.data.length) (hi : s.data.length < 2^64)
    (actor : cdw s 4 < 2^128) (flag : cdw s 228 ≤ 1) (sur : cdw s 292 < 2^128)
    (gas : 1500 ≤ b.gasLeft)
    (main : ∀ G, b.gasLeft-1500 ≤ G → ∃ u N g,
      SFunc.RunExact prog s (St b (Config.args s ++ [Nat.toB256 422,Nat.toB256 Config.selector])
        startMem G) t_04d3_c84 (.returned (St u [Nat.toB256 Config.selector] N (g+1)))) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  refine succeeds (k := 180) (c := 91) (f := t_0193_c180)
    image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ?_
  let G := b.gasLeft-815
  obtain ⟨u,N,g,run⟩ := main G (by unfold G; omega)
  refine ⟨St u [Nat.toB256 Config.selector] N g,?_⟩
  rw [show b.gasLeft-(91+74) = G+650 by unfold G; omega]
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_callRet rfl (decode fork (by wroom) off fits hi actor flag sur) ?_
  simp only [Config.args,List.cons_append,List.nil_append]
  owalk 2
  refine rx_callRet rfl run ?_
  exact rx_dest rx_stop

end Blanc.Lift.FlatSafeOwner.Live.Catalog
