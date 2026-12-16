import FlatV.AllMain
import FlatV.D6Model
import FlatV.SignReport

namespace Blanc.Lift.FlatSafeOwner.Reference
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b a : Devm} {id key digest : Nat} {p : Profile} {signed : List Nat → Bool}

/-- Fix the meaning of the model verifier on the actual statement (with its signed
deadline, if any) and the code answering for profile `id` read as `p`: the pinned
leanSPHINCS-f verifier of built-in profile 1, which the owner calls in place, or a
configured profile's adapter and dependency (`Sign.LsfPinned`). No assumption about a
positive reply. -/
structure Reusable (s : Sevm) (b : Devm) (id : Nat) (p : Profile) (key digest : Nat)
    (signed : List Nat → Bool) : Prop where
  pins : Sign.LsfPinned s b id p
  model : ∀ sig, signed sig = LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) sig

/-- Any acceptance on a state that keeps the pinned code is the model's verdict. -/
theorem Reusable.sound (h : Reusable s b id p key digest signed)
    (fork : CoveredFork s.benvStat.fork) (kept : Sign.CodeKept b a) {sig : Bytes}
    (yes : Accepts s a id p (Nat.toB256 key) (Nat.toB256 digest) (Nat.toB256 0) (Nat.toB256 0) sig) :
    signed (sig.map UInt8.toNat) = true := by
  rw [← toB256_mod key,← toB256_mod digest] at yes
  have ok := (Sign.lsf_accepts fork (h.pins.keep kept) (Nat.mod_lt key (by decide))
    (Nat.mod_lt digest (by decide)) yes).2
  have w : (2:Nat)^256 = 256^32 := by norm_num
  rw [w,be_mod,be_mod] at ok
  rw [h.model]
  exact ok

end Blanc.Lift.FlatSafeOwner.Reference
