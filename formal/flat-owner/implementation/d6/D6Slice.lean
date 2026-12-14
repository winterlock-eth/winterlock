import FlatV.D6Decode
import FlatV.D6Input

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem sliced {ptr len start stop : B256}
    (run : SFunc.Run prog s (St b (ptr :: len :: start :: stop :: tag :: S) M G)
      t_0414_c17 (.returned d)) :
    ∃ g, d = St b ((stop - start) :: (start + ptr) :: S) M g := by
  have p := run.cut
  ow at p
  obr p with ordered
  ow at p
  obr p with fits
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩
end Blanc.Lift.D6Profile
