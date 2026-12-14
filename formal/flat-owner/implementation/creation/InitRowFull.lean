import FlatV.InitCalls

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (words)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (put)
set_option autoImplicit false

/-- The runtime relation ignores padding. Creation starts from zero and
also needs the unused high bits of the two packed words. -/
structure FullWords (s : Sevm) (b d : Devm) (k : Nat) (fields : Nat → Nat) (epoch : Nat) : Prop where
  rawPermissions : words s d (k+2) =
    put 232 8 (put 224 8 (put 160 64 (put 0 160 (words s b (k+2))
      (fields 64)) (fields 96)) (fields 128)) (fields 160)
  rawTag : words s d (k+4) =
    put 64 64 (put 0 64 (words s b (k+4)) (words s b 0 % 2^64)) epoch

variable {s : Sevm} {b d : Devm} {k epoch : Nat} {fields : Nat → Nat}

theorem FullWords.permissions (full : FullWords s b d k fields epoch)
    (old : words s b (k+2) = 0) (scope : fields 64 = 0) (start : fields 96 = 0)
    (height : fields 128 = 0) (mask : fields 160 = 3) : words s d (k+2) = 3 * 2^232 := by
  rw [full.rawPermissions,old,scope,start,height,mask]
  decide

theorem FullWords.tag (full : FullWords s b d k fields epoch)
    (old : words s b (k+4) = 0) (era : words s b 0 % 2^64 = 1) (ep : epoch = 0) :
    words s d (k+4) = 1 := by
  rw [full.rawTag,old,era,ep]
  decide

end Blanc.Lift.Init.Member
