import FlatV.MemberRelay
import FlatV.VoteSuccess

/-! Both `isValidSignature` overloads at the member's entry: `Vote.succeedsVoting` in the
delegated frame, relayed by the proxy. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatProxy Migration MemberCall
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {x : MemberCall}

/-- Both signature selectors at the member's entry return their magic value, keep storage,
end without error, and the result is unique. The calldata premises are stated on the member's
call (the delegated frame has the same calldata, `delegated`). `Voting` and the caller's
answers are stated on the delegated frame (`MemberCall.inner`, `MemberCall.start`): the
verifier and the caller's `nonce()` and `VERSION()` are called from there, one call level
below the member. The gas is the implementation's 4,000,000 with the proxy's overhead
(`memberGas`). -/
theorem succeedsVoting (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (zero : x.s.value = 0)
    (layout : Vote.Layout x.s) (hi : x.s.data.length < 2^64)
    (span : Sign.pos x.s + Sign.size x.s ≤ x.s.data.length) (voting : Vote.Voting x.inner x.start)
    (tx : Sign.kind x.s ≠ 2 → Sign.nonce x.s + 1 < 2^256 ∧ Vote.NonceAnswer x.inner x.start)
    (version : cdw x.s 0 / 2^224 = 0x20c13b0b → Vote.VersionAnswer x.inner x.start)
    (gas : memberGas x.s x.b 4000000 32 ≤ x.b.gasLeft) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.output = Sign.magic x.s ∧
      post.getStor = x.b.getStor ∧ post.error = none ∧ ∀ out, Exec 0 x.s x.b out → out = .ok post := by
  obtain ⟨paid, fuel, word, after⟩ := memberGas_funds ok gas
  obtain ⟨raw, ⟨run⟩, out, st, -⟩ :=
    Vote.succeedsVoting (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩
      fork zero layout hi span voting tx version fuel word
  have len : raw.output.length = 32 := by
    rw [out]
    exact word_length _
  obtain ⟨post, exec, out', state, err, -, unique⟩ :=
    relay ok fork (by omega) paid run (by rw [len]; decide) (by rw [len]; exact after)
  exact ⟨post, exec, out'.trans out, (fromState state).trans st, err, unique⟩

end Blanc.Lift.FlatSafeOwner.Live.Member
