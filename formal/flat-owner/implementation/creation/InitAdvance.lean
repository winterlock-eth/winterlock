import FlatV.InitCalls
import FlatV.InitAdvanceRead
import FlatV.InitAdvanceWrite

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner _root_.Blanc.Lift.FlatSafeOwner.Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The two writes of the compiled group update and its returned head. -/
theorem advanceFields {dest : Nat} {fields : Nat → Nat} {ptr : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (576+n))
    (ht : dest < 2^128) (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) M G) t_07fc_c18 (.returned d)) :
    let w := sto b s.currentTarget
    Room d.memory (f+576) n ∧ Keeps M d.memory f ∧ d.stack = Nat.toB256 (f+480) :: S ∧
      HeadUpdate dest fields w (sto d s.currentTarget) ∧
      sto d s.currentTarget (installHead dest w+1) =
        put 64 64 (w (installHead dest w+1)) (countAt dest w) ∧
      HeadAt d.memory (f+480) (installHash dest fields w) (epochAt dest w) (countAt dest w) := by
  obtain ⟨_,_,_,same,remaining,keep,digest,p⟩ := Member.advance_read fork room ht lo outside key fits run
  rw [← same] at digest p
  obtain ⟨left,final,stack,stored,packed,memory⟩ := Member.advance_write fork remaining digest p
  rw [same] at stored packed memory
  rw [show f+96+384 = f+480 by omega] at stack memory
  rw [show f+96+480 = f+576 by omega] at left
  exact ⟨left,keep.thenKeep final (by omega),stack,stored,packed,memory⟩

end Blanc.Lift.Init.Member
