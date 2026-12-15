import FlatV.Lift
import Local.Lift

namespace Blanc.Lift.Init.Member
open Jaune OwnerEvm

def creation (args : Bytes) : ByteArray :=
  ⟨(code.data.toList ++ (FlatSafeOwner.code.data.toList ++ args)).toArray⟩

theorem member_init {s : Sevm} {b d : Devm} {args : Bytes}
    (image : s.code = creation args) (run : Exec 0 s b (.ok d)) :
    SProg.Run cert.prog s b d := by
  refine lifted (dataBytes := FlatSafeOwner.code.data.toList ++ args) ?_ run
  rw [image]
  simp only [creation,List.toList_toArray]

end Blanc.Lift.Init.Member
