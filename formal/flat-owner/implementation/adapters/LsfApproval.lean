import FlatV.LsfSuccess
import FlatV.LiveApprove

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {p : Profile} {id key md : Nat} {sig : Bytes}

/-- Supply the outer call contract for every static frame the owner can
enter. The dependency code is carried through any earlier static call. -/
theorem lsf_accepts (fork : CoveredFork s.benvStat.fork) (depth : 2 ≤ s.depth)
    (pins : LsfPins s b p) (dep : p.dependency < 2^160) (params : p.parameters = 0)
    (keyBound : key < 2^256) (mdBound : md < 2^256)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 md) (sig.map UInt8.toNat) = true) :
    Accepts s b (Nat.toB256 p.adapter).toAdr (adapterInput p key md sig) := by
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

/-- All owner liveness paths consume this predicate. A reusable signature
requires index and height zero, and the compiled adapter checks zero parameters. -/
theorem lsf_approval {digest ptr len : B256}
    (fork : CoveredFork s.benvStat.fork) (depth : 2 ≤ s.depth)
    (pins : LsfPins s b (evmProfile s b id)) (params : (evmProfile s b id).parameters = 0)
    (keyBound : key < 2^256)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest.toNat)
      ((s.data.sliceD ptr.toNat len.toNat 0).map UInt8.toNat) = true) :
    Approval s b id key 0 0 digest ptr len :=
  lsf_accepts fork depth pins (Nat.mod_lt _ (by decide : 0 < 2^160)) params keyBound
    (B256.toNat_lt _) ok

end Blanc.Lift.FlatSafeOwner.Live
