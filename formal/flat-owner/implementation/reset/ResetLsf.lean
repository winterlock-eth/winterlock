import FlatV.ResetProof
import FlatV.ConfigLsf

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
variable {s : Sevm} {b d : Devm}

/-- The two profiles can differ. The exact runtime premises in each
check refer to that call's own adapter and dependency. -/
theorem reset_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (height : (issuerKey s b).height = 0) :
    Config.LsfCheck s b (issuerKey s b) (resetHash s (words s b) 0) 164 ∧
    Config.LsfCheck s b (rootKey s) (resetHash s (words s b) 1) 196 := by
  have auth := (reset image fresh fork sel run).1
  exact ⟨Config.Approved.lsf fork height auth.release,Config.Approved.lsf fork rfl auth.acceptance⟩

end Blanc.Lift.FlatSafeOwner.Reset
