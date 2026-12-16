import FlatV.WotsApproval
import FlatV.LiveVerifyTable
import FlatV.VoteSuccess
import FlatV.SignResult

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

/-- Both Safe overloads signed with a key of a configured table profile whose adapter is
`D6Profile` and whose dependency is the verified WOTS D6 runtime (`D6Pins`), from the
reference D6 verifier's acceptance: the configured-profile path of `Vote.succeedsVoting`.
The account nonce and the owner's index rule (`rule`) select the leaf the verifier checks.
The premises are `Vote.Voting`'s without `index`, `small` and `walk`, plus the table route
(`table`, `present`, `pins`, a call depth of at least 2 for the adapter's own call) and the
reference acceptance `ok` with the profile's parameter word. The built-in D6 key (code 3)
is `Vote.d6_succeeds`. -/
theorem d6_table_vote_succeeds {idx : Nat} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : s.value = 0) (layout : Vote.Layout s)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (split : Vote.Split s)
    (digest : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (self : (selfCode s b).toList ≠ []) (genesis : GenesisHashes s b)
    (allowed : Sign.Allowed s b) (gate : Gate s b (Sign.voter s b).id)
    (table : builtinCode (Sign.voter s b).id = 0)
    (present : ProfilePresent b (tableAt (sto b s.currentTarget) (mapSlot (Sign.voter s b).id 4)))
    (pins : D6Pins s b (tableAt (sto b s.currentTarget) (mapSlot (Sign.voter s b).id 4)))
    (depth : 2 ≤ s.depth) (rule : Sign.Index s (Sign.voter s b) idx)
    (ok : d6Verify (tableAt (sto b s.currentTarget) (mapSlot (Sign.voter s b).id 4)).parameters
      (Sign.voter s b).material (Sign.signedDigest s b) idx (Sign.voter s b).height
      ((Sign.signature s).map UInt8.toNat) = true)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ Vote.NonceAnswer s b)
    (version : cdw s 0 / 2^224 = 0x20c13b0b → Vote.VersionAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = Sign.magic s ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨-, height, small, len⟩ := D6Profile.Live.shape ok
  rw [Sign.signature, sliceD_length] at len
  have hpp : Sign.proofPtr s < 2^66 := by
    have := split.ptr
    unfold Sign.proofPtr Sign.start
    split <;> omega
  have e := Vote.index_eq rule
  subst e
  refine Vote.succeedsVoting image fresh fork zero layout hi span
    ⟨split, digest, self, genesis, allowed, rule, small, ?_⟩ tx version gas bound
  refine VerifyWalk.table fork gate table (rowView_id_lt s b _) len small
    (by simp only [Nat.reducePow]; omega) present ?_
  rw [OwnerEvm.toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  exact d6_accepts fork depth pins (by unfold tableAt; exact Nat.mod_lt _ (by decide))
    (Sign.rowView_material_lt s b _) (show Sign.signedDigest s b < 2^256 from Hk_lt _) ok

end Blanc.Lift.FlatSafeOwner.Live
