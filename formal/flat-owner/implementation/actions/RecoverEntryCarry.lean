import FlatV.RecoverEntryRelease

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b u v : Devm} {id pk idx depth : Nat} {digest ptr len : B256}

theorem Preserves.trans (pr : Preserves b u) (qr : Preserves u v) : Preserves b v := by
  refine ⟨fun a => (qr.stor a).trans (pr.stor a),?_⟩
  intro a ne
  exact (qr.code a (by rwa [pr.code a ne])).trans (pr.code a ne)

/-- Every code assumption of the approval still holds after a previous
verifier call. No equality of the whole EVM state is required. -/
theorem Approval.preserved (ok : Approval s b id pk idx depth digest ptr len)
    (enabled : Enabled s b id) (pr : Preserves b u) :
    Approval s u id pk idx depth digest ptr len := by
  have eq : evmProfile s u id = evmProfile s b id := by unfold evmProfile; rw [pr.words_eq]
  have code : u.state.getCode (Nat.toB256 (evmProfile s b id).adapter).toAdr =
      b.state.getCode (Nat.toB256 (evmProfile s b id).adapter).toAdr := checkedCode pr enabled.checked.1
  unfold Approval at *
  rw [eq]
  refine ⟨ok.depth,by rw [code]; exact ok.plain,ok.regular,?_⟩
  intro msg frame same gas
  rw [code] at frame
  refine ok.answer msg frame ?_ gas
  intro a nonempty
  have h : u.state.getCode a = b.state.getCode a := pr.code a nonempty
  exact (same a (by rwa [h])).trans h

end Blanc.Lift.FlatSafeOwner.Live
