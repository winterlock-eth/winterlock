import FlatV.D6Lift

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem seedMask (n : Nat) :
    n &&& 340282366920938463463374607431768211455 = n % 2^128 := and_low_mask n 128

theorem decodeKey {last : B256}
    (run : SFunc.Run prog s (St b (Nat.toB256 260 :: last :: tag :: S) M G) t_037b_c13 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) :: S) M gas ∧
      cdw s 292 < 2^128 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with seed
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  have bound := cdw_lt s 292
  simp only [Nat.reducePow] at bound
  onorm at seed eq
  simp only [seedMask,Nat.reducePow] at seed
  cases eq
  exact ⟨_,rfl,by simp only [Nat.reducePow]; omega⟩

/-- The first word is the domain constant embedded by the compiled D6 adapter. -/
def keyOf (root seed : Nat) :=
  Hk (be 32 0x8f359b954d7f6b5f8098a59ef74dfd558e55b643f104acc44fc1bcb95b1ff781 ++
    be 32 root ++ be 32 seed)

theorem commit {seed root : Nat} (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128)
    (bound : seed < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 seed :: Nat.toB256 root :: tag :: S) M G)
      t_0201_c14 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (keyOf root seed) :: S) m gas ∧ Mem.Wf m ∧
      mword m 64 = Nat.toB256 256 := by
  have p := run.cut
  ow at p
  okec at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  unfold mword at fp
  onorm at eq
  rw [fp] at eq
  onorm at eq
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at eq
  onorm at eq
  simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,read_96,Nat.reduceAdd,
    ← toU8_append,kec_toU8,← List.append_assoc] at eq
  simp only [List.set,seedMask,Nat.mod_eq_of_lt bound] at eq
  cases eq
  refine ⟨_,_,rfl,by mem_disch,?_⟩
  unfold mword
  mem_simp

end Blanc.Lift.D6Profile
