import FlatV.UpdateAdvanceRead

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad G n ptr dest : Nat}
    {fields : Nat → Nat} {tag : B256} {S : List B256}

/-- Advance the current group commitment, preserving previously allocated
objects and all code. The only counter prerequisite is a non-wrapping next count. -/
theorem advance (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f (576+n)) (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (high : f ≤ 78000) (aligned : M.size%32=0) (af : (f+pad)%32=0) (small : pad<32)
    (ht : dest < 2^128) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields)
    (count : countAt dest (words s b) < 2^64) (stack : S.length ≤ 36) (gas : 120000 ≤ G) :
    ∃ c m g, G ≤ g+120000 ∧ m.size=f+576+pad ∧ Room m (f+576) n ∧ Keeps M m f ∧
      (∀ a, c.getCode a=b.getCode a) ∧ HeadUpdate dest fields (words s b) (words s c) ∧
      HeadAt m (f+480) (installHash dest fields (words s b)) (epochAt dest (words s b))
        (countAt dest (words s b)) ∧
      SFunc.RunExact prog s (St b (Nat.toB256 ptr :: Nat.toB256 dest :: tag :: S) M G)
        t_1cc8_c98 (.returned (St c (Nat.toB256 (f+480) :: S) m g)) := by
  suffices Reaches prog s (St b (Nat.toB256 ptr :: Nat.toB256 dest :: tag :: S) M G)
      t_1cc8_c98 (AdvancedTo b G f pad S) by
    obtain ⟨_,⟨c,m,g,left,size,code,rfl⟩,run⟩ := this
    obtain ⟨post,keep,_,head,atHead⟩ := advanceFields fork room ht lower outside key fits
      (_root_.Blanc.Lift.Init.Member.erase_exact run)
    exact ⟨_,_,_,left,size,post,keep,code,head,atHead,run⟩
  have push := fork.rules_push0
  have wf := room.wf
  have sz : M.size = M.size := rfl
  fpay 80
  fwalk 3
  fby rx_mloadN (i' := 64) rfl rfl aligned (by omega) room.free (by wroom)
  fwalk 4
  onorm
  rowMove sz -> a0 atIndex 64 withSize M.size padding 0
  fpay 20
  fwalk 3
  rowMove a0 -> a1 atIndex f withSize (max M.size (f+32+pad)) padding pad
  fpay 30
  fwalk 5
  fby rx_swap1
  rowMove a1 -> a2 atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 30
  fwalk 4
  fby rx_swap1
  rowMove a2 -> a3 atIndex (f+64) withSize (f+96+pad) padding pad
  refine advanceRead fork write ?_ a3 high af small ht outside count stack (by omega) (by omega)
  refine ⟨by mem_disch,?_,by omega,by omega⟩
  mem_simp

end Blanc.Lift.FlatSafeOwner.Live.Update
