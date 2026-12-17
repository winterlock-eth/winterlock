import FlatV.ResetFront
import FlatV.RetireDecode
import FlatV.RetireManager
import FlatV.EditLogFrame

/-! After `_begin`: `next.row` decoded again (entry 94) and the final `_manager(next.row)`
(entry 119). -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Entry 94: the `uint128` word at calldata 68 (`next.row`). -/
theorem rowArg
    (run : SFunc.Run prog s (St b (Nat.toB256 68 :: Nat.toB256 100 :: tag :: S) M G) t_409e_c94 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s 68) :: S) M g ∧ cdw s 68 < 2^128 := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with h
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 160) (by decide) rfl p
  obtain ⟨g1,rfl,lt⟩ := arg128 e
  clear e
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl,lt⟩

/-- The tail of the reset body: `_manager(next.row)` and the return. -/
theorem finish {f n E x : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (managerSpace + n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (acceptPos s) ::
      Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_08c4_c124 (.done (.returned d))) :
    cdw s 68 < 2^128 ∧ Manager s b (Nat.toB256 (cdw s 68)) ∧
      ∃ a m g, a.state = b.state ∧ a.logs = b.logs ∧ d = St a S m g := by
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 94) (by decide) rfl p
  obtain ⟨g1,rfl,lt⟩ := rowArg e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 119) (by decide) rfl p
  have log := Edit.silentCall (k := 119) (by decide) rfl e
  obtain ⟨mgr,a,m,g,fe,sa,rfl,_⟩ :=
    manager_check (n := n) fork lt (by unfold managerSpace at room; exact ⟨room.wf,room.free,room.low,by
      have := room.high; omega⟩) e
  clear e
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  exact ⟨lt,mgr,a,m,gas,sa,log,rfl⟩

end Blanc.Lift.FlatSafeOwner.Reset
