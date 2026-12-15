import FlatV.LiveApprove
import FlatV.LiveDigestRow
import FlatV.SignProof

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b u : Devm} {idx : Nat}

/-- Conditions evaluated in the calling frame, before reading the account nonce. -/
structure Ready (s : Sevm) (b : Devm) (idx : Nat) : Prop where
  row : FreshRow s b (Sign.row s)
  kind : Sign.kind s ≤ 2
  cap : Sign.proofLen s ≤ 32768
  allowed : Sign.Allowed s b
  enabled : Enabled s b (Sign.voter s b).id
  height : (Sign.voter s b).height ≤ 64
  index : Sign.Index s (Sign.voter s b) idx
  answer : Approval s b (Sign.voter s b).id (Sign.voter s b).material idx
    (Sign.voter s b).height (Nat.toB256 (Sign.signedDigest s b))
    (Nat.toB256 (Sign.proofPtr s)) (Nat.toB256 (Sign.proofLen s))

theorem Ready.preserved (ok : Ready s b idx) (pr : Preserves b u) : Ready s u idx := by
  have v : Sign.voter s u = Sign.voter s b := by unfold Sign.voter; rw [pr.words_eq]
  have r : stored s u (Sign.row s) = stored s b (Sign.row s) := by
    unfold stored; rw [pr.words_eq]
  refine ⟨⟨ok.row.width,?_,?_⟩,ok.kind,ok.cap,⟨ok.allowed.caller,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [pr.words_eq,r]; exact ok.row.era
  · rw [pr.words_eq,r]; exact ok.row.epoch
  · rw [v]; exact ok.allowed.scope
  · rw [v]; exact ok.allowed.right
  · rw [v]; exact ok.enabled.preserved pr
  · rw [v]; exact ok.height
  · rw [v]; exact ok.index
  have p : evmProfile s u (Sign.voter s b).id = evmProfile s b (Sign.voter s b).id := by
    unfold evmProfile; rw [pr.words_eq]
  have a : u.state.getCode (Nat.toB256 (evmProfile s b (Sign.voter s b).id).adapter).toAdr =
      b.state.getCode (Nat.toB256 (evmProfile s b (Sign.voter s b).id).adapter).toAdr := by
    refine pr.code _ ?_
    intro empty
    apply ok.enabled.checked.1.1
    rw [ByteArray.size_eq_length_toList,empty]
    rfl
  unfold Approval Sign.signedDigest
  rw [v,p,pr.words_eq]
  refine ⟨ok.answer.depth,by rw [a]; exact ok.answer.plain,ok.answer.regular,
    ?_⟩
  intro msg frame code gas
  rw [a] at frame
  refine ok.answer.answer msg frame (fun addr ne => ?_) gas
  have eq : u.state.getCode addr = b.state.getCode addr := pr.code addr ne
  exact (code addr (by rwa [eq])).trans eq

end Blanc.Lift.FlatSafeOwner.Live.Vote
