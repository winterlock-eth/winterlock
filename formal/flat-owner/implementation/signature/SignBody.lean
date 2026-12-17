import FlatV.SignVersion

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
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
      t_4501_c125 (.returned d)) :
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
        M G) t_042e_c115 (.returned d)) :
    ∃ g t rest raw, SFunc.Run prog s (St b (sliceLen s 36 :: slicePtr s 36 ::
      Nat.toB256 (cdw s 4) :: t :: rest) M g) t_149c_c126 (.returned raw) ∧
      ∃ gas, d = St raw (Nat.toB256 (cdw s 0 / 2^224 * 2^224) :: S) raw.memory gas := by
  have p := run.cut
  ow at p
  obtain ⟨raw,Y,_,same,len,⟨gas,guard⟩,p⟩ := skip (k := 126) fork (by decide) (by decide) rfl rfl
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

/-- The legacy entry: exactly 66 data bytes, the version gate, then the hash of the 66 bytes into
the validator. The gate's call keeps storage and every account's code; the validator runs on the
state the call leaves. -/
theorem legacy_body (fork : CoveredFork s.benvStat.fork) (init : Initial M)
    (run : SFunc.Run prog s (St b (sliceLen s 36 :: slicePtr s 36 :: sliceLen s 4 :: slicePtr s 4 ::
        tag :: S) M G) t_08e4_c111 (.returned d)) :
    (sliceLen s 4).toNat = 66 ∧ From14 s b ∧ ∃ u g m t rest raw, u.getStor = b.getStor ∧ CodeKept b u ∧
      Initial m ∧
      SFunc.Run prog s (St u (sliceLen s 36 :: slicePtr s 36 ::
        Nat.toB256 (kec (s.data.sliceD (slicePtr s 4).toNat 66 0)) :: t :: rest) m g)
        t_149c_c126 (.returned raw) ∧
      ∃ gas, d = St raw (Nat.toB256 (cdw s 0 / 2^224 * 2^224) :: S) raw.memory gas := by
  have p := run.cut
  ow at p
  obrto p with size
  swap
  · ow at p
    obr p with ok
    exact (size (eqCheck_ne_zero ok)).elim
  have length := eqCheck_ne_zero (eqCheck_eq_zero size)
  onorm at length
  ow at p
  obtain ⟨_,c,gate,p⟩ := call (k := 184) (by decide) rfl p
  obtain ⟨v,stack,st,ck,room,_,yes⟩ := versionRun (f := 128) (n := 0) fork (init (96+0) (by decide)) gate
  rw [St.self stack rfl] at p
  ow at p
  obr p with good
  have accepted := yes (eqCheck_eq_zero (eqCheck_ne_zero good))
  have init0 : Initial c.memory := by
    intro n upper
    obtain ⟨wf,fp,lo,_⟩ := room
    exact ⟨wf,fp,lo,upper⟩
  refine ⟨by rw [length]; decide,accepted,?_⟩
  have fp := (init0 0 (by decide)).free
  ow at p
  obtain ⟨_,_,copy,p⟩ := call (k := 125) (by decide) rfl p
  onorm at copy
  rw [length,fp] at copy
  have initRead : Initial (c.memory.read 64 32).2 := by
    intro n upper
    obtain ⟨wf,fp,lo,hi⟩ := init0 n upper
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
  obtain ⟨raw,Y,_,same,len,⟨gas,guard⟩,p⟩ := skip (k := 126) fork (by decide) (by decide) rfl rfl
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
  refine ⟨c,gas,_,_,_,raw,st,ck,?_,guard,_,rfl⟩
  intro n upper
  obtain ⟨wf,fp,lo,hi⟩ := init' n upper
  exact ⟨by mem_disch,fp,lo,hi⟩

end Blanc.Lift.FlatSafeOwner.Sign
