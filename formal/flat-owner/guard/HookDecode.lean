import FlatV.HookCopy

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def slot (s : Sevm) := 4 + cdw s 292
def length (s : Sevm) := cdw s (slot s)
def offset (s : Sevm) := slot s + 32

private theorem signatures {i : Nat} (small : i < 2^65)
    (run : SFunc.Run prog s (St b (Nat.toB256 i :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_0ff9_c47 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s i) :: Nat.toB256 (i+32) :: S) M g ∧
      cdw s i < 2^64 ∧ i+32+cdw s i ≤ s.data.length := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with bound
  ow at p
  obr p with fits
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  have width := cdw_lt s i
  onorm at eq bound fits
  cases eq
  refine ⟨_,rfl,?_⟩
  omega

theorem decoded (room : Room M 128 0)
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_103e_c21 (.returned d)) :
    offset s < 2^66 ∧ length s < 2^64 ∧ offset s + length s ≤ s.data.length ∧
    ∃ sender tail mem gas f, d = St b (sender :: Nat.toB256 (length s) :: Nat.toB256 (offset s) :: tail) mem gas ∧
      Room mem f (2^128+64) := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=50) (by decide) rfl p
  obtain ⟨_,_,rfl⟩ := validateAddress a
  ow at p
  simp only [List.set] at p
  obr p with data
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=51) (by decide) rfl p
  obtain ⟨_,_,m,f,rfl,left⟩ := copyData room a
  ow at p
  simp only [List.set] at p
  obtain ⟨_,_,a,p⟩ := enter (k:=52) (by decide) rfl p
  obtain ⟨_,_,rfl⟩ := validateOperation a
  iterate 2
    ow at p
    simp only [List.set] at p
    obtain ⟨_,_,a,p⟩ := enter (k:=50) (by decide) rfl p
    obtain ⟨_,_,rfl⟩ := validateAddress a
  ow at p
  simp only [List.set] at p
  obr p with width
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=47) (by decide) rfl p
  onorm at width a
  have word := cdw_lt s 292
  have small : slot s < 2^65 := by unfold slot; omega
  obtain ⟨_,rfl,limit,span⟩ := signatures small a
  ow at p
  simp only [List.set] at p
  obtain ⟨_,_,a,p⟩ := enter (k:=50) (by decide) rfl p
  obtain ⟨_,_,rfl⟩ := validateAddress a
  ow at p
  simp only [List.set] at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨by unfold offset; omega,limit,span,_,_,m,_,f,rfl,left⟩

end Blanc.Lift.FlatTransactionGuard.Hook
