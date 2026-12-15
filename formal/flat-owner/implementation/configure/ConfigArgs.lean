import FlatV.ConfigAnswer

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false

def args (s : Sevm) := [Nat.toB256 (cdw s 292),sliceLen s 260,slicePtr s 260,
  Nat.toB256 (cdw s 228),Nat.toB256 36,Nat.toB256 (cdw s 4)]

end Blanc.Lift.FlatSafeOwner.Config
