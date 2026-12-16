import FlatV.EditChecks
import FlatV.RetireManager

/-! The end of `edit` (entry 23): `_manager(survivor)`, then return. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The survivor argument names a live manager row whose profile is active (retire's `Manager`:
rights bit 0 of `rowAt(survivor)` and `active(profile)`). -/
def Survivor (s : Sevm) (d : Devm) : Prop := Manager s d (Nat.toB256 (cdw s 324))

theorem Survivor.state {a : Devm} (h : a.state = d.state) : Survivor s a ↔ Survivor s d :=
  Manager.state h _

/-- Both branches end here, after the last write and event. -/
theorem finishManager {e x posLen posPtr grantPos target signer : B256}
    (fork : CoveredFork s.benvStat.fork) (bound : cdw s 324 < 2^128) (room : Room M f (managerSpace + n))
    (p : SFunc.RunCut prog s [] (St b (e :: x :: Nat.toB256 (cdw s 324) :: posLen :: posPtr :: grantPos ::
      Nat.toB256 68 :: target :: signer :: tag :: S) M G) t_13d5_c23 (.done (.returned d))) :
    Survivor s b ∧ ∃ a m g, a.state = b.state ∧ a.logs = b.logs ∧ d = St a S m g := by
  have hS := fork.shanghaiOnwards
  unfold managerSpace at room
  ow at p
  obtain ⟨_,_,e1,p⟩ := call (k := 119) (by decide) rfl p
  have log := silentCall (k := 119) (by decide) rfl e1
  obtain ⟨mgr,a,m,g,fe,sa,rfl,_⟩ := manager_check fork bound (by simpa only [Nat.add_assoc] using room) e1
  ow at p
  obtain ⟨g',eq⟩ := ric_ret p
  cases eq
  exact ⟨mgr, a, _, _, sa, log, rfl⟩

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.finishManager
