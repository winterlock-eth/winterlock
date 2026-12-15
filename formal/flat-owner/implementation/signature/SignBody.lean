import FlatV.SignAbi

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The envelope header and length are decoded by the common ABI helper. -/
theorem envelope_bounds (bound : InBounds s 36) :
    pos s < 2^65 ∧ size s < 2^64 ∧ pos s + size s ≤ s.data.length := by
  refine ⟨?_,bound.length,bound.span⟩
  have offset := bound.offset
  unfold pos slicePtr sliceWord
  rw [toNat_toB256']
  omega

def Initial (M : Mem) := ∀ n : Nat, 128+n < 2^256 → Room M 128 n

private theorem legacy_copy {ptr : B256} (init : Initial M)
    (run : SFunc.Run prog s (St b (Nat.toB256 128 :: Nat.toB256 66 :: ptr :: tag :: S) M G)
      t_326e_c131 (.returned d)) :
    ∃ m g, d = St b (Nat.toB256 194 :: S) m g ∧ Initial m ∧
      (m.read 128 66).1 = s.data.sliceD ptr.toNat 66 0 := by
  have p := run.cut
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  refine ⟨_,_,rfl,?_,?_⟩
  · intro n upper
    obtain ⟨wf,fp,lo,hi⟩ := init n upper
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp
  have wf := (init 0 (by decide)).wf
  rw [read_write_disj (by mem_disch) (by left; decide),read_write_self wf (by rw [sliceD_length])]

theorem digest_body (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (sliceLen s 36 :: slicePtr s 36 :: Nat.toB256 (cdw s 4) :: tag :: S)
        M G) t_06f0_c79 (.returned d)) :
    ∃ g t rest raw, SFunc.Run prog s (St b (sliceLen s 36 :: slicePtr s 36 ::
      Nat.toB256 (cdw s 4) :: t :: rest) M g) t_165b_c130 (.returned raw) ∧
      ∃ gas, d = St raw (Nat.toB256 (cdw s 0 / 2^224 * 2^224) :: S) raw.memory gas := by
  have p := run.cut
  ow at p
  obtain ⟨raw,Y,_,same,len,⟨gas,guard⟩,p⟩ := skip (k := 130) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  have small : cdw s 0 / 2^224 < 2^32 := by have := cdw_lt s 0; omega
  simp only [Nat.reducePow] at small
  rw [Nat.mod_eq_of_lt small] at eq
  cases eq
  exact ⟨gas,_,_,raw,guard,_,rfl⟩

theorem legacy_body (fork : CoveredFork s.benvStat.fork) (init : Initial M)
    (run : SFunc.Run prog s (St b (sliceLen s 36 :: slicePtr s 36 :: sliceLen s 4 :: slicePtr s 4 ::
        tag :: S) M G) t_0729_c81 (.returned d)) :
    (sliceLen s 4).toNat = 66 ∧ ∃ g m t rest raw, Initial m ∧
      SFunc.Run prog s (St b (sliceLen s 36 :: slicePtr s 36 ::
        Nat.toB256 (kec (s.data.sliceD (slicePtr s 4).toNat 66 0)) :: t :: rest) m g)
        t_165b_c130 (.returned raw) ∧
      ∃ gas, d = St raw (Nat.toB256 (cdw s 0 / 2^224 * 2^224) :: S) raw.memory gas := by
  have p := run.cut
  ow at p
  obr p with size
  have length := eqCheck_ne_zero size
  onorm at length
  refine ⟨by rw [length]; decide,?_⟩
  have fp := (init 0 (by decide)).free
  ow at p
  obtain ⟨_,_,copy,p⟩ := call (k := 131) (by decide) rfl p
  onorm at copy
  rw [length,fp] at copy
  have initRead : Initial (M.read 64 32).2 := by
    intro n upper
    obtain ⟨wf,fp,lo,hi⟩ := init n upper
    exact ⟨by mem_disch,fp,lo,hi⟩
  obtain ⟨m,_,rfl,init',payload⟩ := legacy_copy initRead copy
  have fp' := (init' 0 (by decide)).free
  ow at p
  okec at p
  ow at p
  onorm at p
  rw [fp'] at p
  onorm at p
  simp only [read_snd,read_extend,payload] at p
  obtain ⟨raw,Y,_,same,len,⟨gas,guard⟩,p⟩ := skip (k := 130) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  have small : cdw s 0 / 2^224 < 2^32 := by have := cdw_lt s 0; omega
  simp only [Nat.reducePow] at small
  rw [Nat.mod_eq_of_lt small] at eq
  cases eq
  refine ⟨gas,_,_,_,raw,?_,guard,_,rfl⟩
  intro n upper
  obtain ⟨wf,fp,lo,hi⟩ := init' n upper
  exact ⟨by mem_disch,fp,lo,hi⟩

end Blanc.Lift.FlatSafeOwner.Sign
