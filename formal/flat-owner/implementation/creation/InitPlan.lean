import FlatV.InitCalls

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false

structure Plan (m : Mem) (id pk : Nat) : Prop where
  era : mword m 832 = Nat.toB256 1
  row : mword m 864 = Nat.toB256 0
  profile : mword m 896 = Nat.toB256 id
  material : mword m 928 = Nat.toB256 pk

end Blanc.Lift.Init.Member
