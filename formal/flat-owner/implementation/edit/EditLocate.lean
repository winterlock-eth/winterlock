import FlatV.EditKey

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {off ptr q target G : Nat} {S : List B256}

private theorem locate {x a head c t e h j : B256} (fork : CoveredFork s.benvStat.fork)
    (bound : ptr+192 < 2^256) (lower : 128 ≤ ptr) (low : 128 ≤ q) (high : q < 2^256) (size : target < 2^128)
    (wf : Mem.Wf M) (atQ : mword M q = Nat.toB256 ptr)
    (key : KeyAt s M ptr off) (fits : Fits s off)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 q :: x :: a :: head :: c :: t :: e ::
      Nat.toB256 ptr :: Nat.toB256 target :: h :: j :: S) M G) (tailAt 47 t_2018_c143) (.done (.returned d))) :
    Stored s d (mapSlot target 3) off := by
  ow at p
  okec at p
  walk 7 at p
  onorm at p
  have small : 340282366920938463463374607431768211455 &&& target = target := by
    rw [Nat.and_comm, and128, Nat.mod_eq_of_lt size]
  simp only [small,scratch] at p
  onorm at p
  simp only [small] at p
  mem_simp at p
  unfold mword at atQ
  rw [atQ] at p
  refine write (ptr := ptr) fork bound ?_ fits p
  refine key.transport (f := ptr+192) ?_ lower le_rfl
  intro i l u
  unfold mword
  mem_simp

theorem install {x y a head c t e h j : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M q 128) (lo : 128 ≤ ptr) (hi : ptr+192 ≤ q) (size : target < 2^128)
    (key : KeyAt s M ptr off) (fits : Fits s off)
    (p : SFunc.RunCut prog s [] (St b (x :: y :: a :: head :: c :: t :: e ::
      Nat.toB256 ptr :: Nat.toB256 target :: h :: j :: S) M G) t_2018_c143 (.done (.returned d))) :
    Stored s d (mapSlot target 3) off := by
  obtain ⟨wf,fp,low,high⟩ := room
  have hS := fork.shanghaiOnwards
  walk 5 at p
  onorm at p
  rw [fp] at p
  walk 42 at p
  onorm at p
  refine locate (ptr := ptr) fork (by omega) lo low (by omega) size (by mem_disch) ?_ ?_ fits p
  · unfold mword
    mem_simp
  · refine key.transport ?_ lo hi
    intro i l u
    unfold mword
    mem_simp
end Blanc.Lift.FlatSafeOwner.Edit
