import FlatV.ConfigFront

/-! The ABI copy of the calldata profile into memory (entry 117): the size check, the
allocation of six words (entry 180), both address checks and the bool check. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}

theorem ProfileAt.keep {m : Mem} {p : Nat} {q : Profile} (h : ProfileAt M p q) (k : Keeps M m f)
    (above : p + 192 ≤ f) : ProfileAt m p q :=
  { h with
    adapter := (k _ h.lo (by omega)).trans h.adapter
    runtime := (k _ (by have := h.lo; omega) (by omega)).trans h.runtime
    dependency := (k _ (by have := h.lo; omega) (by omega)).trans h.dependency
    dependencyRuntime := (k _ (by have := h.lo; omega) (by omega)).trans h.dependencyRuntime
    parameters := (k _ (by have := h.lo; omega) (by omega)).trans h.parameters
    oneTime := (k _ (by have := h.lo; omega) (by omega)).trans h.oneTime }

private theorem allocate (fp : (M.read 64 32).1.toB256 = Nat.toB256 f)
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_3ecb_c180 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 f :: S)
      ((M.read 64 32).2.write 64 (Nat.toB256 (f+192)).toBytes) gas := by
  have p := run.cut
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  rw [fp]
  onorm
  exact ⟨_,rfl⟩

private theorem canonical (x : Nat) (bound : x < 2) :
    Nat.toB256 x = Nat.toB256 (if decide (x ≠ 0) = true then 1 else 0) := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> rfl

/-- `abi.decode` of the calldata profile at 36 into a fresh six-word memory struct. -/
theorem copy {last : B256} (room : Room M f (192+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 36 :: last :: tag :: S) M G) t_43aa_c117 (.returned d)) :
    ∃ m g, d = St b (Nat.toB256 f :: S) m g ∧ Room m (f+192) n ∧ Keeps M m f ∧
      ProfileAt m f (proposed s) ∧ cdw s 196 < 2 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := cfgEnter (k := 180) (by decide) rfl p
  obtain ⟨_,rfl⟩ := allocate fp a
  clear a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := cfgEnter (k := 181) (by decide) rfl p
  obtain ⟨_,rfl,adapter⟩ := arg160 a
  clear a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := cfgEnter (k := 181) (by decide) rfl p
  obtain ⟨_,rfl,dependency⟩ := arg160 a
  clear a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := cfgEnter (k := 162) (by decide) rfl p
  obtain ⟨_,rfl,flag⟩ := argBool a
  clear a
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  simp only [Nat.reduceMod, Nat.reducePow] at adapter dependency flag
  refine ⟨_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_,
    ⟨lo,by omega,?_,?_,?_,?_,?_,?_,adapter,dependency⟩,flag⟩
  · mem_simp
  · intro i a h
    unfold mword
    mem_simp
  all_goals
    simp only [mword,proposed]
    mem_simp
  exact canonical _ flag

end Blanc.Lift.FlatSafeOwner.Config
