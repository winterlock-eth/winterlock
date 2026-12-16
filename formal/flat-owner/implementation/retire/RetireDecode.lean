import FlatV.RetireSlice
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-! Entries 160-163 and 166 return through shared tails (entries 76 and 15),
which `.branchTo` runs in place. Entries 161 and 162 serve other methods' decoders. -/

theorem arg128 {off : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_3cfc_c160 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^128 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  have bound := cdw_lt s (off % 2^256)
  simp only [Nat.reducePow] at bound
  onorm at h eq
  simp only [and128, Nat.reducePow] at h
  cases eq
  exact ⟨g,rfl,by simp only [Nat.reducePow]; omega⟩

theorem arg64 {off : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_3fbf_c163 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^64 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  have bound := cdw_lt s (off % 2^256)
  simp only [Nat.reducePow] at bound
  onorm at h eq
  cases eq
  exact ⟨g,rfl,by simp only [Nat.reducePow]; omega⟩

/-- A `bool` argument: the word is 0 or 1. -/
theorem argBool {off : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_3d2b_c162 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  have bound := cdw_lt s (off % 2^256)
  simp only [Nat.reducePow] at bound
  onorm at h eq
  cases eq
  refine ⟨g,rfl,?_⟩
  simp only [Nat.reducePow]
  split at h <;> omega

/-- The head check of a calldata struct of two words (`Signed`): returns its start. -/
theorem structTwo {a e : B256}
    (run : SFunc.Run prog s (St b (a :: e :: tag :: S) M G) t_3d3a_c166 (.returned d)) :
    ∃ g, d = St b (a :: S) M g := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

/-- The head check of a calldata struct of six words (`Key`): returns its start. -/
theorem structSix {a e : B256}
    (run : SFunc.Run prog s (St b (a :: e :: tag :: S) M G) t_3d1b_c161 (.returned d)) :
    ∃ g, d = St b (a :: S) M g := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

/-- `retireGroup(uint128,uint64,Signed,uint128)`: the four head words; the third is
the start of `Signed`, whose offset fits in 64 bits. -/
theorem decode
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_41b0_c92 (.returned d)) :
    ∃ g,
      d = St b (Nat.toB256 (cdw s 100) :: Nat.toB256 (signedPos s) :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: S) M g ∧
      cdw s 4 < 2^128 ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^64 ∧ cdw s 100 < 2^128 := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 160) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h1⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a2,p⟩ := enter (k := 163) (by decide) rfl p
  onorm at a2
  obtain ⟨_,rfl,h2⟩ := arg64 a2
  ow at p
  obr p with off
  ow at p
  obtain ⟨_,_,st,p⟩ := enter (k := 166) (by decide) rfl p
  obtain ⟨_,rfl⟩ := structTwo st
  ow at p
  obtain ⟨_,_,a3,p⟩ := enter (k := 160) (by decide) rfl p
  onorm at a3
  obtain ⟨_,rfl,h3⟩ := arg128 a3
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  have bound := cdw_lt s 68
  onorm at off hd
  simp only [Nat.reducePow] at bound off h1 h2 h3
  have h4 : cdw s 68 < 2^64 := by
    simp only [Nat.reducePow]
    omega
  cases hd
  refine ⟨_,St.congrStack ?_,h1,h2,h4,h3⟩
  simp only [List.set, signedPos]

/-- `signed.deadline`: the compiler decodes a one-word tuple from the struct start. -/
theorem deadlineArg {a : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 a :: Nat.toB256 (a + 32) :: tag :: S) M G)
      t_4210_c88 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (a % 2^256)) :: S) M g ∧ cdw s (a % 2^256) < 2^64 := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with short
  ow at p
  obtain ⟨_,_,a1,p⟩ := enter (k := 163) (by decide) rfl p
  obtain ⟨_,rfl,h⟩ := arg64 a1
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl,h⟩

def deadlineOf (s : Sevm) := cdw s (signedPos s % 2^256)

theorem deadline
    (run : SFunc.Run prog s (St b (Nat.toB256 (signedPos s) :: Nat.toB256 (signedPos s + 32) :: tag :: S) M G)
      t_4210_c88 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (deadlineOf s) :: S) M g ∧ deadlineOf s < 2^64 :=
  deadlineArg run

/-- Checked `uint64` addition (`epoch + 1`): panics on overflow. -/
theorem addRun {x y : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 x :: Nat.toB256 y :: tag :: S) M G) t_45df_c173 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (x % 2^64 + y % 2^64) :: S) M g ∧ x % 2^64 + y % 2^64 < 2^64 := by
  have p := run.cut
  ow at p
  obrto p with h
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  onorm at h eq
  simp only [mask64, Nat.reducePow] at h eq
  have hx := Nat.mod_lt x (show 0 < 2^64 by decide)
  have hy := Nat.mod_lt y (show 0 < 2^64 by decide)
  simp only [Nat.reducePow] at hx hy
  cases eq
  refine ⟨g,St.congrStack ?_,?_⟩
  · simp only [List.set, Nat.reducePow]
    congr 2
    omega
  · simp only [Nat.reducePow]
    omega

end Blanc.Lift.FlatSafeOwner
