import FlatV.WotsApproval
import FlatV.VoteSuccess

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

/-- D6 transaction approval through both Safe selectors. The account
nonce and the owner's index rule select the leaf the verifier checks. -/
theorem d6_vote_succeeds {idx : Nat} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : s.value = 0) (layout : Vote.Layout s)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s)
    (digestEq : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (row : FreshRow s b (Sign.row s)) (kind : Sign.kind s ≤ 2)
    (allowed : Sign.Allowed s b) (enabled : Enabled s b (Sign.voter s b).id)
    (depth : 2 ≤ s.depth) (rule : Sign.Index s (Sign.voter s b) idx)
    (pins : D6Pins s b (evmProfile s b (Sign.voter s b).id))
    (ok : d6Verify (evmProfile s b (Sign.voter s b).id).parameters (Sign.voter s b).material
      (Sign.signedDigest s b) idx (Sign.voter s b).height ((Sign.signature s).map UInt8.toNat) = true)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s+1 < 2^256 ∧ Vote.NonceAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = Sign.magic s ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨_,height,_,len⟩ := D6Profile.Live.shape ok
  rw [Sign.signature,sliceD_length] at len
  refine Vote.succeeds (idx := idx) image fresh fork zero layout hi span fits digestEq
    ⟨row,kind,by omega,allowed,enabled,height,rule,?_⟩ tx gas bound
  refine d6_approval (digest := Nat.toB256 (Sign.signedDigest s b))
    (ptr := Nat.toB256 (Sign.proofPtr s)) (len := Nat.toB256 (Sign.proofLen s))
    fork depth pins ?_ ?_
  · simp only [Sign.voter,lookupData]
    split_ifs
    · exact sto_lt ..
    all_goals decide
  · have ptr : Sign.proofPtr s < 2^256 := by unfold Sign.proofPtr; omega
    simp only [OwnerEvm.toNat_toB256',
      Nat.mod_eq_of_lt (show Sign.signedDigest s b < 2^256 from Hk_lt _),
      Nat.mod_eq_of_lt ptr,Nat.mod_eq_of_lt (by omega : Sign.proofLen s < 2^256)]
    exact ok

end Blanc.Lift.FlatSafeOwner.Live
