import FlatV.VoteVote
import FlatV.VoteVersion
import FlatV.VoteSplit
import FlatV.LiveSurvival
import FlatV.SignResult
import Jaune.KeccakSpec

/-! The conditions of a successful signature check, stated at the entry
state, and their transport to the states the caller's static calls
(`VERSION()` on the legacy overload, `nonce()` for transactions) leave:
same storage, every nonempty code kept. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b u : Devm}

/-- Transaction signatures ask the caller for its incremented nonce. On the
legacy overload this call follows the caller's `VERSION()` call, so the
answer is asked of every state with the entry state's storage and nonempty
code (a static call keeps both). -/
structure NonceAnswer (s : Sevm) (b : Devm) : Prop where
  depth : s.depth ≠ 0
  regular : s.benvStat.rules.isPrecomp s.caller = false
  answer : ∀ u : Devm, u.getStor = b.getStor → Sign.CodeKept b u →
    getDelegatedCodeAddress (u.state.getCode s.caller) = none ∧
    ∃ V, V ≤ 500000 ∧ RunsAt s u.state s.caller [0xaf, 0xfe, 0xd0, 0xe0] (toU8 (be 32 (Sign.nonce s + 1))) V

/-- A signature check on the default path: the voter's key is the built-in
leanSPHINCS-f (code 1, height 0, a 4,660-byte proof), the envelope is well
formed and hashes to the asked digest, the voter may sign this kind, and the
pinned verifier accepts the proof under the voter's key and the signed
digest, on every state a static call can leave. -/
structure Ready (s : Sevm) (b : Devm) : Prop where
  split : Split s
  lane : Sign.kind s ≠ 1
  digest : Sign.asked s = Sign.envelopeHash s (Sign.message s)
  self : (selfCode s b).toList ≠ []
  genesis : GenesisHashes s b
  allowed : Sign.Allowed s b
  gate : Gate s b (Sign.voter s b).id
  builtin : builtinCode (Sign.voter s b).id = 1
  height : (Sign.voter s b).height = 0
  length : Sign.proofLen s = 4660
  pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
    Nat.toB256 (builtinProfile 1).dependencyRuntime
  approval : ∀ u : Devm, u.getStor = b.getStor → Sign.CodeKept b u →
    Accepts s u (Nat.toB256 (builtinProfile 1).dependency).toAdr
      ((Nat.toB256 (Sign.voter s b).material).toBytes ++
        ((Nat.toB256 (Sign.signedDigest s b)).toBytes ++ s.data.sliceD (Sign.proofPtr s) 4660 0))

/-- A signature check with a one-time key: the voter's key is the built-in
WOTS D6 (code 3, height 1 to 64, `D6Verifies`), the vote is a transaction
(operation 0 or 1: `_vote` reverts for a message at height not 0) whose
nonce lies in the key's window, and the index is `2·(nonce - start) + kind`.
The envelope, digest, scope, rights and gate conditions are those of `Ready`.
`key` states the D6 facts at the entry state; `D6Verifies.preserved` carries
them to the states the caller's static calls leave. -/
structure ReadyD6 (s : Sevm) (b : Devm) : Prop where
  split : Split s
  tx : Sign.kind s ≠ 2
  digest : Sign.asked s = Sign.envelopeHash s (Sign.message s)
  self : (selfCode s b).toList ≠ []
  genesis : GenesisHashes s b
  allowed : Sign.Allowed s b
  gate : Gate s b (Sign.voter s b).id
  start : (Sign.voter s b).start ≤ Sign.nonce s
  window : Sign.nonce s - (Sign.voter s b).start < 2^((Sign.voter s b).height - 1)
  key : D6Verifies s b (Sign.voter s b).id (Sign.voter s b).material (Sign.voter s b).height
    (Sign.signedDigest s b) (2 * (Sign.nonce s - (Sign.voter s b).start) + Sign.kind s)
    (Sign.proofLen s) (Nat.toB256 (Sign.proofPtr s))

/-- The paths the vote walks cover: `Ready` (leanSPHINCS-f) or `ReadyD6`. -/
def Voting (s : Sevm) (b : Devm) : Prop := Ready s b ∨ ReadyD6 s b

/-- The index `_vote` passes to `_verify` (`Sign.Index`'s value). -/
def voteIndex (s : Sevm) (r : RowData) : Nat :=
  if r.height = 0 then 0 else 2 * (Sign.nonce s - r.start) + Sign.kind s

theorem Voting.split (ok : Voting s b) : Split s := Or.elim ok (fun r => r.split) (fun r => r.split)

theorem Voting.digest (ok : Voting s b) : Sign.asked s = Sign.envelopeHash s (Sign.message s) :=
  Or.elim ok (fun r => r.digest) (fun r => r.digest)

theorem Voting.height_le (ok : Voting s b) : (Sign.voter s b).height ≤ 64 :=
  Or.elim ok (fun r => by have := r.height; omega) (fun r => r.key.depth.2)

/-- What the vote reads that both paths share, on a state with the entry
state's storage and nonempty code: the same row and signed digest, genesis
hashes, gate and rights. -/
theorem keepCommon (self : (selfCode s b).toList ≠ []) (genesis : GenesisHashes s b)
    (gate : Gate s b (Sign.voter s b).id) (allowed : Sign.Allowed s b)
    (st : u.getStor = b.getStor) (kept : Sign.CodeKept b u) :
    Sign.voter s u = Sign.voter s b ∧ Sign.signedDigest s u = Sign.signedDigest s b ∧
      GenesisHashes s u ∧ Gate s u (Sign.voter s b).id ∧ Sign.Allowed s u := by
  have key : genesisMaterial s u = genesisMaterial s b := by
    unfold genesisMaterial selfCode
    rw [kept _ self]
  have stor : sto u s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun st) s.currentTarget)
  have v : Sign.voter s u = Sign.voter s b := Sign.rowView_keep st key
  have p : planWord s u = planWord s b := Sign.planWord_keep st key
  refine ⟨v, ?_, ⟨genesis.fact, by rw [key]; exact genesis.stamp⟩,
    ⟨by rw [stor]; exact gate.admitted, by rw [stor]; exact gate.unretired⟩,
    Sign.allowed_keep st.symm allowed⟩
  unfold Sign.signedDigest Sign.approvalDigest Sign.approvalWord
  rw [p, Sign.rowView_keep st key]

theorem Voting.keep (ok : Voting s b) (st : u.getStor = b.getStor) (kept : Sign.CodeKept b u) :
    Sign.voter s u = Sign.voter s b ∧ Sign.signedDigest s u = Sign.signedDigest s b ∧
      GenesisHashes s u ∧ Gate s u (Sign.voter s b).id ∧ Sign.Allowed s u :=
  Or.elim ok (fun r => keepCommon r.self r.genesis r.gate r.allowed st kept)
    (fun r => keepCommon r.self r.genesis r.gate r.allowed st kept)

/-- An account whose code hash is the pinned verifier's has code. -/
theorem pinned_code {x : Adr} (h : extHash b x = Nat.toB256 (builtinProfile 1).dependencyRuntime) :
    (b.getCode x).toList ≠ [] := by
  intro e
  have sz : (b.getCode x).size = 0 := by rw [ByteArray.size_eq_length_toList, e]; rfl
  unfold extHash at h
  split at h
  · exact absurd h (by decide +kernel)
  · rw [ByteArray.keccak_eq_fips_of_le 0 _ _ (by omega), List.drop_zero, sz, List.take_zero,
      ← Bytes.keccak_eq_fips] at h
    exact absurd h (by decide +kernel)

/-- What the vote reads, on a state with the entry state's storage and
nonempty code: the same row, plan and signed digest, gate, pinned code and
rights. -/
theorem Ready.keep (ok : Ready s b) (st : u.getStor = b.getStor) (kept : Sign.CodeKept b u) :
    Sign.voter s u = Sign.voter s b ∧ Sign.signedDigest s u = Sign.signedDigest s b ∧
      GenesisHashes s u ∧ Gate s u (Sign.voter s b).id ∧
      extHash u (Nat.toB256 (builtinProfile 1).dependency).toAdr =
        Nat.toB256 (builtinProfile 1).dependencyRuntime ∧ Sign.Allowed s u := by
  have key : genesisMaterial s u = genesisMaterial s b := by
    unfold genesisMaterial selfCode
    rw [kept _ ok.self]
  have stor : sto u s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun st) s.currentTarget)
  have v : Sign.voter s u = Sign.voter s b := Sign.rowView_keep st key
  have p : planWord s u = planWord s b := Sign.planWord_keep st key
  refine ⟨v, ?_, ⟨ok.genesis.fact, by rw [key]; exact ok.genesis.stamp⟩,
    ⟨by rw [stor]; exact ok.gate.admitted, by rw [stor]; exact ok.gate.unretired⟩,
    (extHash_kept (pinned_code ok.pinned) (kept _ (pinned_code ok.pinned))).trans ok.pinned,
    Sign.allowed_keep st.symm ok.allowed⟩
  unfold Sign.signedDigest Sign.approvalDigest Sign.approvalWord
  rw [p, Sign.rowView_keep st key]

/-- The index rule and the key path at a state with the entry state's storage
and nonempty code, for the index `voteIndex` and the envelope's proof. -/
theorem Voting.path (ok : Voting s b) (st : u.getStor = b.getStor) (kept : Sign.CodeKept b u) :
    Sign.Index s (Sign.voter s b) (voteIndex s (Sign.voter s b)) ∧
      KeyPath s u (Sign.voter s b) (Sign.signedDigest s b) (voteIndex s (Sign.voter s b)) (Sign.proofLen s)
        (Nat.toB256 (Sign.proofPtr s)) := by
  have hpp : Sign.proofPtr s < 2^66 := by
    have := (Voting.split ok).ptr
    unfold Sign.proofPtr Sign.start
    split <;> omega
  rcases ok with r | r
  · have i0 : voteIndex s (Sign.voter s b) = 0 := by simp only [voteIndex, r.height, ↓reduceIte]
    rw [i0]
    refine ⟨.inl ⟨r.height, r.lane, rfl⟩, .inl ⟨r.builtin, r.height, rfl, r.length,
      (r.keep st kept).2.2.2.2.1, ?_⟩⟩
    rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    exact r.approval u st kept
  · have h0 : (Sign.voter s b).height ≠ 0 := by have := r.key.depth.1; omega
    have i1 : voteIndex s (Sign.voter s b) = 2 * (Sign.nonce s - (Sign.voter s b).start) + Sign.kind s := by
      simp only [voteIndex, h0, ↓reduceIte]
    rw [i1]
    exact ⟨.inr ⟨h0, r.tx, r.start, r.window, rfl⟩, .inr (r.key.preserved ⟨fun a => congrFun st a, kept⟩)⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
