import FlatV.EditAdvanceRead
import FlatV.EditAdvanceWrite

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The two writes of the compiled group update and its returned head. -/
theorem advanceFields {dest : Nat} {fields : Nat → Nat} {ptr : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (576+n))
    (ht : dest < 2^128) (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) M G) t_1bf0_c97 (.returned d)) :
    let w := sto b s.currentTarget
    Room d.memory (f+576) n ∧ Keeps M d.memory f ∧ d.stack = Nat.toB256 (f+480) :: S ∧
      HeadUpdate dest fields w (sto d s.currentTarget) ∧ HeadAt d.memory (f+480) (installHash dest fields w) (epochAt dest w) (countAt dest w) := by
  obtain ⟨_,_,_,same,remaining,keep,digest,p⟩ := advance_read fork room ht lo outside key fits run
  rw [← same] at digest p
  obtain ⟨left,final,stack,stored,memory⟩ := advance_write fork remaining digest p
  rw [same] at stored memory
  rw [show f+96+384 = f+480 by omega] at stack memory
  rw [show f+96+480 = f+576 by omega] at left
  exact ⟨left,keep.thenKeep final (by omega),stack,stored,memory⟩

theorem advance {ptr : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (576+n))
    (ht : cdw s 36 < 2^128) (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : KeyAt s M ptr 68) (fits : Fits s 68)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: Nat.toB256 (cdw s 36) :: tag :: S) M G) t_1bf0_c97 (.returned d)) :
    let w := sto b s.currentTarget
    Room d.memory (f+576) n ∧ Keeps M d.memory f ∧ d.stack = Nat.toB256 (f+480) :: S ∧
      Advanced s w (sto d s.currentTarget) ∧ HeadAt d.memory (f+480) (writeHash s w) (oldEpoch s w) (newCount s w) := by
  obtain ⟨left,keep,stack,h,head⟩ := advanceFields fork room ht lo outside key.generic fits.generic run
  exact ⟨left,keep,stack,h.edit,head⟩

end Blanc.Lift.FlatSafeOwner.Edit
