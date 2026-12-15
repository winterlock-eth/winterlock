import FlatV.UpdateOpeningBlank
import FlatV.LiveRow

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G z : Nat}
    {tag : B256} {S : List B256}

/-- The extra blank allocation for a stale row also applies to the
aligned scratch buffers used by public digest getters. -/
theorem lookupSized {f : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (320+(320+(320+2048))))
    (layout : 96 ≤ M.size ∧ M.size ≤ f ∧ f ≤ M.size+32 ∧ M.size%32=0 ∧ f%32=0 ∧ f ≤ 3776) (hz : z < 2^128)
    (len : S.length ≤ 40) (gas : 40000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g j : Nat), G ≤ g+40000 ∧ c.state = b.state ∧
      (j = f+320 ∨ j = f+640) ∧ m.size = j+320 ∧ RowFrame m j 2048 (lookupData (words s b) z) ∧
      Keeps M m f ∧ SFunc.RunExact prog s (St b (Nat.toB256 z :: tag :: S) M G) t_085b_c75
        (.returned (St c (Nat.toB256 j :: S) m g)) := by
  suffices Reaches prog s (St b (Nat.toB256 z :: tag :: S) M G) t_085b_c75 (TargetOut b G (f+320) S) by
    obtain ⟨_,⟨c,m,g,j,left,st,choice,sz,rfl⟩,run⟩ := this
    obtain ⟨_,i,stack,frame,_,keeps⟩ := rowLookup (n := 2048) fork room hz
      (_root_.Blanc.Lift.Init.Member.erase_exact run)
    change Nat.toB256 j :: S = Nat.toB256 i :: S at stack
    have := frame.room.high
    obtain rfl : i = j := toB256_eq_of_lt (by omega) (by omega) (List.cons.inj stack).1.symm
    exact ⟨_,_,_,_,left,st,choice,sz,frame,keeps,run⟩
  refine row_prefix (pad := 0) (n := 320+(320+2048)) fork room hz (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) len (by omega) ?_
  intro m g paid sz free
  refine row_until_test (pad := 0) (n := 320+2048) (start := G) fork free
    (by omega) (by omega) (by omega) (by omega) (by omega) len (by omega) paid ?_
  intro u a h dst flag st size' alloc ep left cost _
  have bound : a.size = f+640 := by omega
  fpay 80
  by_cases zero : flag = 0
  · fby rx_btz zero
    refine compare_until_return (cap := f+640) (start := G) (before := b)
      fork bound (by omega) (by omega) (by omega) (by omega) alloc.wf ep hz
      (Nat.mod_lt _ (by decide)) alloc.free st len (by omega) (by omega) ?_
    intro v t j _ _ same size2 room2 budget _ _
    exact chooseTarget fork (by omega) size2 room2 same len (by omega) (by omega)
  fby rx_branchTo_succ (j := 8) (g := t_09fe_c8) zero rfl
  fwalk 3
  exact chooseTarget fork (by omega) bound alloc st len (by omega) (by omega)

/-- The allocator starts at 128 for rowAt and 768 for an edit target.
A stale row needs one extra allocation regardless of which freshness test
failed. The inverse lookup proof supplies the returned fields. -/
theorem lookupAny {f : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (320+(320+(320+2048))))
    (layout : f = 128 ∧ M.size = 96 ∨ f = 768 ∧ M.size = 768) (hz : z < 2^128)
    (len : S.length ≤ 40) (gas : 40000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g j : Nat), G ≤ g+40000 ∧ c.state = b.state ∧
      (j = f+320 ∨ j = f+640) ∧ m.size = j+320 ∧ RowFrame m j 2048 (lookupData (words s b) z) ∧
      Keeps M m f ∧ SFunc.RunExact prog s (St b (Nat.toB256 z :: tag :: S) M G) t_085b_c75
        (.returned (St c (Nat.toB256 j :: S) m g)) := by
  exact lookupSized fork room (by omega) hz len gas

theorem targetLookup (fork : CoveredFork s.benvStat.fork)
    (room : Room M 768 (320+(320+(320+2048)))) (size : M.size = 768) (hz : z < 2^128)
    (len : S.length ≤ 40) (gas : 40000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g j : Nat), G ≤ g+40000 ∧ c.state = b.state ∧
      (j = 1088 ∨ j = 1408) ∧ m.size = j+320 ∧ RowFrame m j 2048 (lookupData (words s b) z) ∧
      Keeps M m 768 ∧ SFunc.RunExact prog s (St b (Nat.toB256 z :: tag :: S) M G) t_085b_c75
        (.returned (St c (Nat.toB256 j :: S) m g)) := by
  exact lookupAny (f := 768) fork room (Or.inr ⟨rfl,size⟩) hz len gas

end Blanc.Lift.FlatSafeOwner.Live.Update
