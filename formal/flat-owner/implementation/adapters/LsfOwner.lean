import FlatV.LsfApproval
import FlatV.LiveRetire
import FlatV.LiveVerifyTable
import FlatV.VoteSuccess
import FlatV.SignResult

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

/-- The verified leanSphincs-f runtime has the code hash that built-in
profile 1 pins. -/
theorem lsf_extHash {x : Adr} (code : b.getCode x = LeanSphincsFVerifier.code) :
    extHash b x = Nat.toB256 (builtinProfile 1).dependencyRuntime := by
  have nb : ¬ (b.getAcct x).Empty := fun h => by
    have z : (b.getCode x).size = 0 := h.1
    rw [code] at z
    exact absurd z (by decide +kernel)
  unfold extHash
  rw [ite_eq_right nb, code]
  exact lsf_pinned

/-- Built-in profile 1: the owner calls the pinned verifier directly with the
3,000,000-gas stipend. When the verified runtime is at the pinned address, a
reference acceptance of the key, digest and proof is the answer the owner needs. -/
theorem lsf_direct {key digest : Nat} {sig : Bytes} (fork : CoveredFork s.benvStat.fork)
    (depth : s.depth ≠ 0) (code : b.getCode lsfDependency = LeanSphincsFVerifier.code)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true) :
    Accepts s b lsfDependency ((Nat.toB256 key).toBytes ++ ((Nat.toB256 digest).toBytes ++ sig)) := by
  have image : b.state.getCode lsfDependency = LeanSphincsFVerifier.code := code
  refine ⟨depth, ?_, lsf_ordinary fork, ?_⟩
  · have size : LeanSphincsFVerifier.code.size ≠ 23 := by decide +kernel
    rw [image]
    unfold getDelegatedCodeAddress
    rw [ite_eq_right (fun h => size h.1)]
  intro msg frame _ gas
  obtain ⟨post, run, clean, out, _⟩ := lsf_runs fork ok msg (frame.code.trans image)
    (by rw [frame.data, toBytes_toB256, toBytes_toB256, List.append_assoc]) frame.rules frame.value
    (by rw [gas]; decide)
  exact ⟨post, run, clean, out⟩

/-- Retirement signed with a built-in leanSphincs-f key, from the reference
verifier's acceptance. Neither the verifier's answer nor the execution of the
owner is a hypothesis. The premises are `ReadyRetirement`'s, with the verified
runtime at the pinned address in place of the code hash and the answer. -/
theorem lsf_retire_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = retireSelector)
    (write : s.isStatic = false) (shape : RetireShape s)
    (deadline : s.benvStat.time.toNat ≤ deadlineOf s)
    (other : cdw s 4 / 2^64 ≠ cdw s 36)
    (issuer : Manager s b (Nat.toB256 (cdw s 4))) (survivor : Manager s b (Nat.toB256 (cdw s 100)))
    (sep : Untouched s b (cdw s 100) (slotOf s b))
    (nonwrap : epochOf s b (slotOf s b) + 1 < 2^64)
    (genesis : GenesisHashes s b)
    (builtin : builtinCode (rowView s b (cdw s 4)).id = 1)
    (height : (rowView s b (cdw s 4)).height = 0)
    (length : cdw s (slicePos s) = 4660)
    (depth : s.depth ≠ 0) (pinned : b.getCode lsfDependency = LeanSphincsFVerifier.code)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 (rowView s b (cdw s 4)).material)
      (be 32 (retireDigestWord s b (cdw s 4) (cdw s 36) (deadlineOf s)))
      ((s.data.sliceD (proofPtr s).toNat 4660 0).map UInt8.toNat) = true)
    (gas : 3590000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Retired s b post ∧ Checks s b post ∧
      ∀ out, Exec 0 s b out → out = .ok post :=
  retire_succeeds image fresh fork value sel
    ⟨write, shape, deadline, other, issuer, survivor, sep, nonwrap, genesis, by
      rw [height, length]
      exact VerifyWalk.lsf fork (issuer_gate shape issuer) builtin (rowView_id_lt s b _) (lsf_extHash pinned)
        (lsf_direct fork depth pinned ok)⟩ gas

/-- Retirement signed with a key of a configured table profile whose adapter is
`LeanSphincsProfile` and whose dependency is the verified leanSphincs-f runtime,
from the reference verifier's acceptance: the configured-profile path of
`retire_succeeds`. The owner checks that the adapter and the dependency are
present (`present`: the stored code hashes match), then calls the adapter, which
calls the verifier; neither answer is a hypothesis. -/
theorem lsf_table_retire_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = retireSelector)
    (write : s.isStatic = false) (shape : RetireShape s)
    (deadline : s.benvStat.time.toNat ≤ deadlineOf s)
    (other : cdw s 4 / 2^64 ≠ cdw s 36)
    (issuer : Manager s b (Nat.toB256 (cdw s 4))) (survivor : Manager s b (Nat.toB256 (cdw s 100)))
    (sep : Untouched s b (cdw s 100) (slotOf s b))
    (nonwrap : epochOf s b (slotOf s b) + 1 < 2^64)
    (genesis : GenesisHashes s b)
    (table : builtinCode (rowView s b (cdw s 4)).id = 0)
    (height : (rowView s b (cdw s 4)).height = 0)
    (present : ProfilePresent b (tableAt (sto b s.currentTarget) (mapSlot (rowView s b (cdw s 4)).id 4)))
    (pins : LsfPins s b (tableAt (sto b s.currentTarget) (mapSlot (rowView s b (cdw s 4)).id 4)))
    (params : (tableAt (sto b s.currentTarget) (mapSlot (rowView s b (cdw s 4)).id 4)).parameters = 0)
    (depth : 2 ≤ s.depth)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 (rowView s b (cdw s 4)).material)
      (be 32 (retireDigestWord s b (cdw s 4) (cdw s 36) (deadlineOf s)))
      ((s.data.sliceD (proofPtr s).toNat (cdw s (slicePos s)) 0).map UInt8.toNat) = true)
    (gas : 3590000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Retired s b post ∧ Checks s b post ∧
      ∀ out, Exec 0 s b out → out = .ok post := by
  have len := lsf_length ok
  rw [sliceD_length] at len
  refine retire_succeeds image fresh fork value sel
    ⟨write, shape, deadline, other, issuer, survivor, sep, nonwrap, genesis,
      VerifyWalk.table fork (issuer_gate shape issuer) table (rowView_id_lt s b _) (by omega) (by decide)
        (by rw [height]; decide) present ?_⟩ gas
  rw [height]
  exact lsf_accepts fork depth pins (by unfold tableAt; exact Nat.mod_lt _ (by decide)) params
    (Sign.rowView_material_lt s b _) (by unfold retireDigestWord statementWord; exact Hk_lt _) ok

/-- Both Safe overloads signed with a built-in leanSphincs-f key, from the
reference verifier's acceptance. The premises are `Vote.Ready`'s, with the
verified runtime at the pinned address in place of the code hash and the
answer. Transactions still require an honest nonce getter, and the legacy
overload the account's version answer. -/
theorem lsf_vote_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : s.value = 0) (layout : Vote.Layout s)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (split : Vote.Split s) (lane : Sign.kind s ≠ 1)
    (digest : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (self : (selfCode s b).toList ≠ []) (genesis : GenesisHashes s b)
    (allowed : Sign.Allowed s b) (gate : Gate s b (Sign.voter s b).id)
    (builtin : builtinCode (Sign.voter s b).id = 1) (height : (Sign.voter s b).height = 0)
    (length : Sign.proofLen s = 4660)
    (depth : s.depth ≠ 0) (pinned : b.getCode lsfDependency = LeanSphincsFVerifier.code)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 (Sign.voter s b).material) (be 32 (Sign.signedDigest s b))
      ((s.data.sliceD (Sign.proofPtr s) 4660 0).map UInt8.toNat) = true)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ Vote.NonceAnswer s b)
    (version : cdw s 0 / 2^224 = 0x20c13b0b → Vote.VersionAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = Sign.magic s ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  have nonempty : (b.getCode lsfDependency).toList ≠ [] := by
    rw [pinned]
    decide +kernel
  exact Vote.succeeds image fresh fork zero layout hi span
    ⟨split, lane, digest, self, genesis, allowed, gate, builtin, height, length, lsf_extHash pinned,
      fun _ _ kept => lsf_direct fork depth ((kept _ nonempty).trans pinned) ok⟩ tx version gas bound

/-- Both Safe overloads signed with a key of a configured table profile whose adapter is
`LeanSphincsProfile` and whose dependency is the verified leanSphincs-f runtime, from the
reference verifier's acceptance: the configured-profile path of `Vote.succeedsVoting`. The
premises are `lsf_vote_succeeds`'s with the table route in place of the built-in one
(`table`, `present`, `pins`, `params` and a call depth of at least 2 for the adapter's own
call), as in `lsf_table_retire_succeeds`. The reference verifier accepts only 4,660-byte
proofs, so no length premise is needed. -/
theorem lsf_table_vote_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : s.value = 0) (layout : Vote.Layout s)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (split : Vote.Split s) (lane : Sign.kind s ≠ 1)
    (digest : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (self : (selfCode s b).toList ≠ []) (genesis : GenesisHashes s b)
    (allowed : Sign.Allowed s b) (gate : Gate s b (Sign.voter s b).id)
    (table : builtinCode (Sign.voter s b).id = 0) (height : (Sign.voter s b).height = 0)
    (present : ProfilePresent b (tableAt (sto b s.currentTarget) (mapSlot (Sign.voter s b).id 4)))
    (pins : LsfPins s b (tableAt (sto b s.currentTarget) (mapSlot (Sign.voter s b).id 4)))
    (params : (tableAt (sto b s.currentTarget) (mapSlot (Sign.voter s b).id 4)).parameters = 0)
    (depth : 2 ≤ s.depth)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 (Sign.voter s b).material) (be 32 (Sign.signedDigest s b))
      ((Sign.signature s).map UInt8.toNat) = true)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ Vote.NonceAnswer s b)
    (version : cdw s 0 / 2^224 = 0x20c13b0b → Vote.VersionAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = Sign.magic s ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  have len := lsf_length ok
  rw [Sign.signature, sliceD_length] at len
  have hpp : Sign.proofPtr s < 2^66 := by
    have := split.ptr
    unfold Sign.proofPtr Sign.start
    split <;> omega
  have i0 : Vote.voteIndex s (Sign.voter s b) = 0 := by simp only [Vote.voteIndex, height, ↓reduceIte]
  refine Vote.succeedsVoting image fresh fork zero layout hi span
    ⟨split, digest, self, genesis, allowed, ?_, ?_, ?_⟩ tx version gas bound
  · rw [i0]
    exact .inl ⟨height, lane, rfl⟩
  · rw [i0]
    decide
  · rw [i0, height]
    refine VerifyWalk.table fork gate table (rowView_id_lt s b _) (by omega) (by decide) (by decide) present ?_
    rw [OwnerEvm.toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    exact lsf_accepts fork depth pins (by unfold tableAt; exact Nat.mod_lt _ (by decide)) params
      (Sign.rowView_material_lt s b _) (show Sign.signedDigest s b < 2^256 from Hk_lt _) ok

end Blanc.Lift.FlatSafeOwner.Live
