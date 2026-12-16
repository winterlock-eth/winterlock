import Local.Lift

namespace Blanc.Lift.Init.Member
open Jaune

/-- FlatMember's creation code followed by its ABI arguments. The member
compares the implementation's code hash with a constant and embeds no
runtime, so the arguments follow the checked image directly. -/
def creation (args : Bytes) : ByteArray :=
  ⟨(code.data.toList ++ args).toArray⟩

theorem member_init {s : Sevm} {b d : Devm} {args : Bytes}
    (image : s.code = creation args) (run : Exec 0 s b (.ok d)) :
    SProg.Run cert.prog s b d := by
  refine lifted (dataBytes := args) ?_ run
  rw [image]
  simp only [creation,List.toList_toArray]

end Blanc.Lift.Init.Member
