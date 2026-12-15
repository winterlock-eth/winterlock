import FlatV.LsfApproval
import FlatV.LiveRetire
import FlatV.VoteSuccess

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

/-- Retirement from a reusable manager's reference signature. Neither
the adapter's answer nor the execution of the owner is a hypothesis. -/
theorem lsf_retire_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = retireSelector) (off : cdw s 68 = 128)
    (fits : 164 + cdw s 132 ≤ s.data.length) (hi : s.data.length < 2^64)
    (write : s.isStatic = false) (group : cdw s 36 < 2^64)
    (other : cdw s 4 / 2^64 ≠ cdw s 36)
    (issuer : CanManage s b (cdw s 4)) (survivor : CanManage s b (cdw s 100))
    (sep : Untouched s b (cdw s 100) (slotOf s b))
    (nonwrap : epochOf s b (slotOf s b) + 1 < 2^64)
    (depth : 2 ≤ s.depth) (height : (stored s b (cdw s 4)).height = 0)
    (pins : LsfPins s b (evmProfile s b (stored s b (cdw s 4)).id))
    (params : (evmProfile s b (stored s b (cdw s 4)).id).parameters = 0)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 (stored s b (cdw s 4)).material)
      (be 32 (retireWord s b).toNat) ((proofBytes s).map UInt8.toNat) = true)
    (gas : 3410000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Retired s b post ∧ Checks s b post ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  refine retire_succeeds image fresh fork value sel off fits hi
    ⟨write,group,other,issuer,survivor,sep,nonwrap,?_,?_⟩ gas
  · have len := lsf_length ok
    rw [proofBytes,sliceD_length] at len
    omega
  · dsimp only [ApprovesRetirement]
    rw [height]
    exact lsf_approval fork depth pins params (sto_lt ..) ok

/-- Both Safe overloads with a reusable signature. Transactions still
require an honest nonce getter. The message path has no such call. -/
theorem lsf_vote_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : s.value = 0) (layout : Vote.Layout s)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s)
    (digestEq : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (row : FreshRow s b (Sign.row s)) (kind : Sign.kind s ≤ 2) (lane : Sign.kind s ≠ 1)
    (allowed : Sign.Allowed s b) (enabled : Enabled s b (Sign.voter s b).id)
    (depth : 2 ≤ s.depth) (height : (Sign.voter s b).height = 0)
    (pins : LsfPins s b (evmProfile s b (Sign.voter s b).id))
    (params : (evmProfile s b (Sign.voter s b).id).parameters = 0)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 (Sign.voter s b).material)
      (be 32 (Sign.signedDigest s b)) ((Sign.signature s).map UInt8.toNat) = true)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s+1 < 2^256 ∧ Vote.NonceAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = Sign.magic s ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  have len := lsf_length ok
  rw [Sign.signature,sliceD_length] at len
  refine Vote.succeeds (idx := 0) image fresh fork zero layout hi span fits digestEq
    ⟨row,kind,by omega,allowed,enabled,by omega,.inl ⟨height,lane,rfl⟩,?_⟩ tx gas bound
  rw [height]
  refine lsf_approval (digest := Nat.toB256 (Sign.signedDigest s b))
    (ptr := Nat.toB256 (Sign.proofPtr s)) (len := Nat.toB256 (Sign.proofLen s))
    fork depth pins params ?_ ?_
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
