import FlatV.D6Commit
import FlatV.D6Verifier
import FlatV.D6Input

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false

structure D6Pins (s : Sevm) (b : Devm) (p : Profile) : Prop where
  adapter : b.getCode (Nat.toB256 p.adapter).toAdr = D6Profile.code
  ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.adapter).toAdr = false
  verifier : b.getCode (Nat.toB256 p.dependency).toAdr = WotsVerifierD6.code
  dependency : s.benvStat.rules.isPrecomp (Nat.toB256 p.dependency).toAdr = false

/-- A proof accepted against this specific WOTS tree and this leaf.
The root is nonzero, excluding the verifier's digit-sum failure word. -/
def D6Valid (p : Profile) (key digest index height : Nat) (sig : Bytes) : Prop :=
  p.parameters = 0 ∧ 0 < height ∧ height ≤ 64 ∧ index < 2^height ∧
  sig.length = 1240 + 24*height ∧
  ∃ root seed, root < 2^256 ∧ root ≠ 0 ∧ root % 2^64 = 0 ∧ seed < 2^128 ∧
    key = D6Profile.keyOf root seed ∧ sig = toU8 (be 32 root ++ be 32 seed) ++ sig.drop 64 ∧
    Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 seed index digest (sig.drop 64) = .word root

end Blanc.Lift.FlatSafeOwner
