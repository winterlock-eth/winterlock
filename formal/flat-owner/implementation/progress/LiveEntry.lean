import FlatV.LiveDispatch
import FlatV.LiveDecode
import FlatV.RetireFront

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b : Devm}

/-- The memory at a selected entry: the free pointer 128 written, 96 bytes. -/

theorem startRoom : Room startMem 128 1152 := by
  unfold startMem
  refine ⟨by mem_disch,?_,by decide,by decide⟩
  rw [read_write_word Mem.wf_empty,toB256_toU8_be]

theorem startSize : startMem.size = 96 := by
  unfold startMem
  rw [Mem.size_write_word_at]
  rfl

end Blanc.Lift.FlatSafeOwner.Live
