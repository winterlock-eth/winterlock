import FlatV.LsfSuccess
import FlatV.LiveAnswer

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {p : Profile} {key md : Nat} {sig : Bytes}

/-- A configured profile whose adapter is `LeanSphincsProfile` and whose
dependency is the verified leanSphincs-f runtime answers one true word on the
owner's call input for index and height zero. Supply the outer call contract
for every static frame the owner can enter. The dependency code is carried
through any earlier static call. -/
theorem lsf_accepts (fork : CoveredFork s.benvStat.fork) (depth : 2 ≤ s.depth)
    (pins : LsfPins s b p) (dep : p.dependency < 2^160) (params : p.parameters = 0)
    (keyBound : key < 2^256) (mdBound : md < 2^256)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 md) (sig.map UInt8.toNat) = true) :
    Accepts s b (Nat.toB256 p.adapter).toAdr (adapterInputAt p key md 0 0 sig) := by
  have image : b.state.getCode (Nat.toB256 p.adapter).toAdr = LeanSphincsProfile.code := pins.adapter
  refine ⟨by omega,?_,pins.ordinary,?_⟩
  · have size : LeanSphincsProfile.code.size ≠ 23 := by decide +kernel
    rw [image]
    unfold getDelegatedCodeAddress
    rw [ite_eq_right (fun h => size h.1)]
  intro msg frame same gas
  have verifier : b.state.getCode (Nat.toB256 p.dependency).toAdr = LeanSphincsFVerifier.code :=
    pins.verifier
  have nonempty : (b.state.getCode (Nat.toB256 p.dependency).toAdr).toList ≠ [] := by
    rw [verifier]
    decide +kernel
  obtain ⟨post,run,out,clean,_⟩ := LeanSphincsProfile.succeeds (s := initSevm msg)
    (b := initDevm msg) (frame.code.trans image) ⟨rfl,rfl⟩
    (by change CoveredFork msg.benv.stat.fork; rwa [frame.rules]) frame.value gas
    (by change msg.depth ≠ 0; rw [frame.depth]; omega)
    dep params keyBound mdBound frame.data ((same _ nonempty).trans verifier)
    (by change msg.benv.stat.rules.isPrecomp _ = false; rw [frame.rules]; exact pins.dependency) ok
  exact ⟨post,run,clean,out⟩

end Blanc.Lift.FlatSafeOwner.Live
