import FlatV.BundleFields
import FlatV.GuardPreview

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

structure Live where
  profile : Guard.Word
  stamp : Guard.Word

def rowInput (id : Nat) : Bytes := [0x49,0xdd,0x85,0x10] ++ toU8 (be 32 id)

/-- The only two words the guard uses, at ABI offsets 0 and 192. -/
structure RowOutput (out : Bytes) (live : Live) : Prop where
  size : out.length = 288
  profile : Bytes.toB256 (out.sliceD 0 32 0) = Nat.toB256 live.profile.val
  stamp : Bytes.toB256 (out.sliceD 192 32 0) = Nat.toB256 live.stamp.val

/-- Successful STATICCALLs preserve storage and every pre-existing
nonempty code image. The latter suffices for confirmed Safe owners. -/
structure StableFrame (before after : Devm) : Prop where
  stor : after.getStor = before.getStor
  code : ∀ a, (before.getCode a).toList ≠ [] → after.getCode a = before.getCode a

theorem StableFrame.trans {a b c : Devm} (first : StableFrame a b) (second : StableFrame b c) :
    StableFrame a c := by
  refine ⟨second.stor.trans first.stor,fun addr nz => ?_⟩
  have eq := first.code addr nz
  exact (second.code addr (by rw [eq]; exact nz)).trans eq

theorem StableFrame.of_state {a b : Devm} (same : b.state = a.state) : StableFrame a b := by
  constructor
  · funext addr
    simp only [Devm.getStor,Devm.getAcct,same]
  intro addr _
  simp only [Devm.getCode,Devm.getAcct,same]

/-- A successful policy check at a counted owner, with the original
storage snapshot and the allowance mapping read from the guard. -/
structure Verified (initial : Devm) (allow : Guard.Allow) (cap : Nat) (rows : Nat → Nat → Live)
    (x : Part) (before : Devm) : Prop where
  unchanged : StableFrame initial before
  active : (rows x.owner (row x)).stamp ≠ 0
  approved : let r := rows x.owner (row x)
             Guard.preview allow cap r.profile r.stamp (evidence x) = some true

end Blanc.Lift.FlatSafeOwner.Bundle
