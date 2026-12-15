import FlatV.WotsSuccess
import FlatV.LiveApprove

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {p : Profile} {id key md index height : Nat} {sig : Bytes}

/-- Supply the outer call contract for every static frame the owner can
enter. The dependency code is carried through any earlier static call. -/
theorem d6_accepts (fork : CoveredFork s.benvStat.fork) (depth : 2 ≤ s.depth)
    (pins : D6Pins s b p) (dep : p.dependency < 2^160)
    (keyBound : key < 2^256) (mdBound : md < 2^256)
    (ok : d6Verify p.parameters key md index height (sig.map UInt8.toNat) = true) :
    Accepts s b (Nat.toB256 p.adapter).toAdr (adapterInputAt p key md index height sig) := by
  have image : b.state.getCode (Nat.toB256 p.adapter).toAdr = D6Profile.code := pins.adapter
  refine ⟨by omega,?_,pins.ordinary,?_⟩
  · have size : D6Profile.code.size ≠ 23 := by decide +kernel
    rw [image]
    unfold getDelegatedCodeAddress
    rw [ite_eq_right (fun h => size h.1)]
  intro msg frame same gas
  have verifier : b.state.getCode (Nat.toB256 p.dependency).toAdr = WotsVerifierD6.code :=
    pins.verifier
  have nonempty : (b.state.getCode (Nat.toB256 p.dependency).toAdr).toList ≠ [] := by
    rw [verifier]
    decide +kernel
  obtain ⟨post,run,out,clean⟩ := D6Profile.Live.succeeds (s := initSevm msg)
    (b := initDevm msg) (frame.code.trans image) ⟨rfl,rfl⟩
    (by change CoveredFork msg.benv.stat.fork; rwa [frame.rules]) frame.value gas
    (by change msg.depth ≠ 0; rw [frame.depth]; omega)
    dep keyBound mdBound frame.data ((same _ nonempty).trans verifier)
    (by change msg.benv.stat.rules.isPrecomp _ = false; rw [frame.rules]; exact pins.dependency) ok
  exact ⟨post,run,clean,out⟩

/-- The shared owner premise for a D6 signature over this exact calldata
slice, nonce-selected index, stored height and digest. -/
theorem d6_approval {digest ptr len : B256}
    (fork : CoveredFork s.benvStat.fork) (depth : 2 ≤ s.depth)
    (pins : D6Pins s b (evmProfile s b id)) (keyBound : key < 2^256)
    (ok : d6Verify (evmProfile s b id).parameters key digest.toNat index height
      ((s.data.sliceD ptr.toNat len.toNat 0).map UInt8.toNat) = true) :
    Approval s b id key index height digest ptr len :=
  d6_accepts fork depth pins (Nat.mod_lt _ (by decide : 0 < 2^160)) keyBound
    (B256.toNat_lt _) ok

end Blanc.Lift.FlatSafeOwner.Live
