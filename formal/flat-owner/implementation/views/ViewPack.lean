import FlatV.EditCalls
import FlatV.DigestMemory

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

def abiRow (r : RowData) : Bytes :=
  toU8 (be 32 r.id ++ be 32 r.material ++ be 32 r.scope ++ be 32 r.start ++
    be 32 r.height ++ be 32 r.rights ++ be 32 r.stamp ++ be 32 r.era ++ be 32 r.epoch)

structure Widths (r : RowData) : Prop where
  scope : r.scope < 2^160
  start : r.start < 2^64
  height : r.height < 256
  rights : r.rights < 256
  era : r.era < 2^64
  epoch : r.epoch < 2^64

theorem widths (w : Nat → Nat) (z : Nat) : Widths (lookupData w z) := by
  dsimp only [lookupData]
  split_ifs
  · constructor <;> exact Nat.mod_lt _ (by decide)
  all_goals constructor <;> decide

end Blanc.Lift.FlatSafeOwner.Views
