import FlatV.UpdateOpeningBlank
import FlatV.LiveRow

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G z : Nat}
    {tag : B256} {S : List B256}

/-- A stale target needs one extra allocation, regardless of which freshness
test rejected the row. The inverse lookup proof supplies the returned fields. -/
theorem targetLookup (fork : CoveredFork s.benvStat.fork)
    (room : Room M 768 (320+(320+(320+2048)))) (size : M.size = 768) (hz : z < 2^128)
    (len : S.length ≤ 40) (gas : 40000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g j : Nat), G ≤ g+40000 ∧ c.state = b.state ∧
      (j = 1088 ∨ j = 1408) ∧ m.size = j+320 ∧ RowFrame m j 2048 (lookupData (words s b) z) ∧
      Keeps M m 768 ∧ SFunc.RunExact prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0831_c74
        (.returned (St c (Nat.toB256 j :: S) m g)) := by
  suffices Reaches prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0831_c74 (TargetOut b G S) by
    obtain ⟨_,⟨c,m,g,j,left,st,choice,sz,rfl⟩,run⟩ := this
    obtain ⟨_,i,stack,frame,_,keeps⟩ := rowLookup (n := 2048) fork room hz
      (_root_.Blanc.Lift.Init.Member.erase_exact run)
    change Nat.toB256 j :: S = Nat.toB256 i :: S at stack
    have := frame.room.high
    obtain rfl : i = j := toB256_eq_of_lt (by omega) (by omega) (List.cons.inj stack).1.symm
    exact ⟨_,_,_,_,left,st,choice,sz,frame,keeps,run⟩
  refine row_prefix (pad := 0) (n := 320+(320+2048)) fork room hz (by omega) (by omega) (by decide)
    (by omega) (by decide) (by decide) len (by omega) ?_
  intro m g paid sz free
  refine row_until_test (pad := 0) (n := 320+2048) (start := G) fork free
    (by omega) (by decide) (by omega) (by decide) (by decide) len (by omega) paid ?_
  intro u a h dst flag st size' alloc ep left cost _
  have bound : a.size = 1408 := by omega
  fpay 80
  by_cases zero : flag = 0
  · fby rx_btz zero
    refine compare_until_return (cap := 1408) (start := G) (before := b)
      fork bound (by decide) (by decide) (by decide) (by decide) alloc.wf ep hz
      (Nat.mod_lt _ (by decide)) alloc.free st len (by omega) (by omega) ?_
    intro v t j _ _ same size2 room2 budget _ _
    exact chooseTarget fork size2 room2 same len (by omega) (by omega)
  fby rx_branchTo_succ (j := 7) (g := t_09d4_c7) zero rfl
  fwalk 3
  exact chooseTarget fork bound alloc st len (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Update
