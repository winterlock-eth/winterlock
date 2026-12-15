import FlatV.D6Check
import Blanc.Lift.Exact
namespace Blanc.Lift.D6Profile
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem jumps_ok : Cert.jumpsOk code cert = true := by
  unfold Cert.jumpsOk
  rw [List.all_eq_true]
  intro p hp
  simp only [cert,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> rw [← jumpsOkNodeT_eq codeTries] <;> decide +kernel

end Blanc.Lift.D6Profile
