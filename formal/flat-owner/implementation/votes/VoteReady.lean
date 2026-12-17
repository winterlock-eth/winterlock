import FlatV.VoteVote
import FlatV.VoteVersion
import FlatV.VoteSplit
import FlatV.LiveSurvival
import FlatV.SignResult
import FlatV.SignIndex
import Jaune.KeccakSpec

/-! The conditions of a successful signature check, stated at the entry
state, and their transport to the states the caller's static calls
(`VERSION()` on the legacy overload, `nonce()` for transactions) leave:
same storage, every nonempty code kept.

`Voting` is the one premise the vote walks take: the envelope, digest,
genesis and rights conditions, the index rule `Sign.Index` for `voteIndex`
(in the verifier's uint64 range), and the key's `VerifyWalk` for the signed
digest, that index and the envelope's proof. Any profile whose signature
method supplies the walk is covered. `Ready` (the built-in leanSPHINCS-f) and
`ReadyD6` (the built-in WOTS D6) give it (`Ready.voting`, `ReadyD6.voting`). -/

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

/-- The index `_vote` passes to `_verify` (`Sign.Index`'s value). -/
def voteIndex (s : Sevm) (r : RowData) : Nat :=
  if r.height = 0 then 0 else 2 * (Sign.nonce s - r.start) + Sign.kind s

/-- `Sign.Index` names one index: `voteIndex`. -/
theorem index_eq {r : RowData} {idx : Nat} (h : Sign.Index s r idx) : idx = voteIndex s r := by
  unfold Sign.Index at h
  rcases h with ⟨h0, -, rfl⟩ | ⟨h0, -, -, -, rfl⟩
  · simp only [voteIndex, h0, ↓reduceIte]
  · simp only [voteIndex, h0, ↓reduceIte]

/-- A signature check whose voter's `_verify` returns: the envelope is well
formed and hashes to the asked digest, the voter may sign this kind, the index
is the signature folder's rule (`Sign.Index`, at `voteIndex`) and fits the
verifier's uint64 (`small`), and `_verify` returns for the voter's key, the
signed digest, that index and the envelope's proof (`walk`, a `VerifyWalk` at
the entry state; `VerifyWalk.mono` carries it to the states the caller's
static calls leave). -/
structure Voting (s : Sevm) (b : Devm) : Prop where
  split : Split s
  digest : Sign.asked s = Sign.envelopeHash s (Sign.message s)
  self : (selfCode s b).toList ≠ []
  genesis : GenesisHashes s b
  allowed : Sign.Allowed s b
  index : Sign.Index s (Sign.voter s b) (voteIndex s (Sign.voter s b))
  small : voteIndex s (Sign.voter s b) < 2^64
  walk : VerifyWalk s b (Sign.voter s b).id (Sign.voter s b).material (Sign.voter s b).height
    (Sign.signedDigest s b) (voteIndex s (Sign.voter s b)) (Nat.toB256 (Sign.proofPtr s))
    (Nat.toB256 (Sign.proofLen s))

/-- What the vote reads, on a state with the entry state's storage and
nonempty code: the same row and signed digest, genesis hashes and rights. -/
theorem keepCommon (self : (selfCode s b).toList ≠ []) (genesis : GenesisHashes s b)
    (allowed : Sign.Allowed s b)
    (st : u.getStor = b.getStor) (kept : Sign.CodeKept b u) :
    Sign.voter s u = Sign.voter s b ∧ Sign.signedDigest s u = Sign.signedDigest s b ∧
      GenesisHashes s u ∧ Sign.Allowed s u := by
  have key : genesisMaterial s u = genesisMaterial s b := by
    unfold genesisMaterial selfCode
    rw [kept _ self]
  have v : Sign.voter s u = Sign.voter s b := Sign.rowView_keep st key
  have p : planWord s u = planWord s b := Sign.planWord_keep st key
  refine ⟨v, ?_, ⟨genesis.fact, by rw [key]; exact genesis.stamp⟩, Sign.allowed_keep st.symm allowed⟩
  unfold Sign.signedDigest Sign.approvalDigest Sign.approvalWord
  rw [p, Sign.rowView_keep st key]

theorem Voting.keep (ok : Voting s b) (st : u.getStor = b.getStor) (kept : Sign.CodeKept b u) :
    Sign.voter s u = Sign.voter s b ∧ Sign.signedDigest s u = Sign.signedDigest s b ∧
      GenesisHashes s u ∧ Sign.Allowed s u :=
  keepCommon ok.self ok.genesis ok.allowed st kept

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

/-- The index rule and the key's walk at a state with the entry state's
storage and nonempty code, for the index `voteIndex` and the envelope's proof. -/
theorem Voting.path (ok : Voting s b) (st : u.getStor = b.getStor) (kept : Sign.CodeKept b u) :
    Sign.Index s (Sign.voter s b) (voteIndex s (Sign.voter s b)) ∧
      VerifyWalk s u (Sign.voter s b).id (Sign.voter s b).material (Sign.voter s b).height
        (Sign.signedDigest s b) (voteIndex s (Sign.voter s b)) (Nat.toB256 (Sign.proofPtr s))
        (Nat.toB256 (Sign.proofLen s)) :=
  ⟨ok.index, ok.walk.mono ⟨fun a => congrFun st a, kept⟩⟩

/-- The built-in leanSPHINCS-f path gives `Voting`: index 0, the pinned
verifier's walk (`VerifyWalk.lsf`). -/
theorem Ready.voting (fork : CoveredFork s.benvStat.fork) (ok : Ready s b) : Voting s b := by
  have hpp : Sign.proofPtr s < 2^66 := by
    have := ok.split.ptr
    unfold Sign.proofPtr Sign.start
    split <;> omega
  have i0 : voteIndex s (Sign.voter s b) = 0 := by simp only [voteIndex, ok.height, ↓reduceIte]
  refine ⟨ok.split, ok.digest, ok.self, ok.genesis, ok.allowed, ?_, ?_, ?_⟩
  · rw [i0]
    exact .inl ⟨ok.height, ok.lane, rfl⟩
  · rw [i0]
    decide
  · rw [i0, ok.height, ok.length]
    refine VerifyWalk.lsf fork ok.gate ok.builtin (rowView_id_lt s b (Sign.row s)) ok.pinned ?_
    rw [OwnerEvm.toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    exact ok.approval b rfl (fun _ _ => rfl)

/-- The built-in WOTS D6 path gives `Voting`: the index `2·(nonce - start) +
kind` below 2^64 (height at most 64), the D6 walk (`VerifyWalk.d6`). -/
theorem ReadyD6.voting (fork : CoveredFork s.benvStat.fork) (ok : ReadyD6 s b) : Voting s b := by
  have h0 : (Sign.voter s b).height ≠ 0 := by have := ok.key.depth.1; omega
  have i1 : voteIndex s (Sign.voter s b) = 2 * (Sign.nonce s - (Sign.voter s b).start) + Sign.kind s := by
    simp only [voteIndex, h0, ↓reduceIte]
  have index : Sign.Index s (Sign.voter s b) (voteIndex s (Sign.voter s b)) := by
    rw [i1]
    exact .inr ⟨h0, ok.tx, ok.start, ok.window, rfl⟩
  refine ⟨ok.split, ok.digest, ok.self, ok.genesis, ok.allowed, index,
    Sign.index64 ok.split.kind ok.key.depth.2 index, ?_⟩
  rw [i1]
  exact VerifyWalk.d6 fork ok.gate (rowView_id_lt s b (Sign.row s)) ok.key

end Blanc.Lift.FlatSafeOwner.Live.Vote
