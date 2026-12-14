import FlatV.LiveEncodeBound

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Arguments
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}
    {dep params key digest idx height ptr len tag : B256} {S : List B256}

private theorem encode_walk (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2880) (stack : S.length ≤ 80) :
    SFunc.RunExact prog s (St b (Nat.toB256 2916 :: len :: ptr :: height :: idx :: digest ::
      key :: params :: dep :: tag :: S) M (G+52+padCharge len+32+copyCharge len+182))
      t_371b_c107 (.returned (St b (endOfArgs (Nat.toB256 2916) len :: S)
        (encodeArgs s M (Nat.toB256 2916) dep params key digest idx height ptr len) G)) := by
  have push := fork.rules_push0
  owalk 5
  refine rx_mstoreN (i' := 2916) (c := 13) rfl size rfl rfl ?_
  owalk 4
  refine rx_mstoreN (i' := 2948) (n := 2976) (c := 7) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mstoreN (i' := 2980) (n := 3008) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mstoreN (i' := 3012) (n := 3040) (c := 7) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 6
  refine rx_mstoreN (i' := 3044) (n := 3072) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 6
  refine rx_mstoreN (i' := 3076) (n := 3104) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mstoreN (i' := 3108) (n := 3136) (c := 7) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mstoreN (i' := 3140) (n := 3168) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 5
  refine rx_calldatacopy (c := copyCharge len) ?_ rfl ?_
  · rw [St.extCost_eq (n := 3200) (by simp only [Mem.size_write_word_at,size]; decide)]
    rfl
  owalk 11
  refine rx_mstoreN (i' := padIndex len) (n := afterCopy len) (c := padCharge len) rfl ?_ rfl rfl ?_
  · refine Mem.size_write_of_size (n := 3200) ?_ (by decide) (sliceD_length _ _ _ _)
    simp only [Mem.size_write_word_at,size]; decide
  owalk 17
  exact rx_ret

/-- Encode all eight words and the actual proof slice, including the zero
written at its end. Gas covers both the dynamic copy and the final padding. -/
theorem encode (fork : CoveredFork s.benvStat.fork) (size : M.size = 2880)
    (bound : len.toNat ≤ 32768) (stack : S.length ≤ 80) (gas : 20000 ≤ G) :
    let m := encodeArgs s M (Nat.toB256 2916) dep params key digest idx height ptr len
    let endPtr := endOfArgs (Nat.toB256 2916) len
    ∃ g, G ≤ g+20000 ∧ m.size%32=0 ∧ endPtr.toNat ≤ m.size ∧ m.size ≤ 37000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 2916 :: len :: ptr :: height :: idx :: digest ::
        key :: params :: dep :: tag :: S) M G) t_371b_c107 (.returned (St b (endPtr :: S) m g)) := by
  obtain ⟨cost,align,inside,high⟩ := bounded bound
  let g := G - (copyCharge len + padCharge len + 266)
  dsimp only
  rw [encoded_size size]
  refine ⟨g,by unfold g; omega,align,inside,high,?_⟩
  have eq : G = g+52+padCharge len+32+copyCharge len+182 := by unfold g; omega
  rw [eq]
  exact encode_walk fork size stack

end Blanc.Lift.FlatSafeOwner.Live
