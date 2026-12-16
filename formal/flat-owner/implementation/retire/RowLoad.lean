import FlatV.RowMemory

/-! `_load(row)`: allocate a row, read the five stored words and decode the key. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem loadRun {z f n : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (512+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 z :: tag :: S) M G) t_1e38_c177 (.returned d)) :
    ∃ a g m, a.state = b.state ∧ d = St a (Nat.toB256 f :: S) m g ∧
      RowAt m f (f+512) f (f+320) (loadData (sto b s.currentTarget) (mapSlot (z % 2^128) 3)) ∧
      Room m (f+512) n ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  onorm at p
  simp only [fp] at p
  onorm at p
  bits
  simp only [scratch, (mod_wide z).1] at p
  rcases ric_branch p with ⟨h,_,q⟩ | ⟨h,_,q⟩
  · ow at q
    obtain ⟨_,_,c,q⟩ := enter (k := 205) (by decide) rfl q
    onorm at c
    obtain ⟨_,rfl⟩ := builtinIdRun c
    ow at q
    obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
    ow at q
    obtain ⟨gas,eq⟩ := ric_ret q
    onorm at eq h
    bits
    simp only [(mod_wide _).2.2] at eq
    mem_simp at eq
    onorm at eq
    cases eq
    refine ⟨_,gas,_,by simp only [loadState],rfl,?_,?_,?_⟩
    · refine ⟨le_refl _,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals unfold mword
      all_goals mem_simp
      all_goals (try congr 1)
      all_goals (try simp only [loadData, Nat.reducePow])
      all_goals (try split)
      all_goals (try rfl)
      all_goals omega
    · refine ⟨by mem_disch,?_,by omega,by omega⟩
      mem_simp
    · intro i lo hi
      unfold mword
      mem_simp
  · ow at q
    obtain ⟨gas,eq⟩ := ric_ret q
    onorm at eq h
    bits
    simp only [(mod_wide _).2.2] at eq h
    mem_simp at eq
    onorm at eq
    simp only [Nat.add_comm 4 (mapSlot _ _)] at eq
    cases eq
    refine ⟨_,gas,_,by simp only [loadState],rfl,?_,?_,?_⟩
    · refine ⟨le_refl _,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals unfold mword
      all_goals mem_simp
      all_goals (try congr 1)
      all_goals (try simp only [loadData, Nat.reducePow, ite_eq_left h])
      all_goals omega
    · refine ⟨by mem_disch,?_,by omega,by omega⟩
      mem_simp
    · intro i lo hi
      unfold mword
      mem_simp

end Blanc.Lift.FlatSafeOwner
