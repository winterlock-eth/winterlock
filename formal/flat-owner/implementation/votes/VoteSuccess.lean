import FlatV.VoteEntry
import FlatV.SignProof

/-! Both `isValidSignature` methods succeed on the default path: the
built-in leanSPHINCS-f key (height 0), a transaction (kind 0) or a message
(kind 2), with enough gas. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {s : Sevm} {b : Devm}

/-- Both signature selectors return their magic value, keep storage, and the
result is unique. The transaction branches include the account nonce read;
the legacy overload also asks the caller's `VERSION()` first. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (zero : s.value = 0) (layout : Layout s)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (ok : Ready s b) (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ NonceAnswer s b)
    (version : cdw s 0 / 2^224 = 0x20c13b0b → VersionAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = Sign.magic s ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  rcases layout with ⟨sel, off⟩ | ⟨sel, first, off, plen⟩
  · obtain ⟨pz, -⟩ := layout32 off
    obtain ⟨o, ⟨D, rfl⟩, run⟩ := entry237_fwd (G := b.gasLeft - (135 + 74)) ok tx fork sel off hi span
      (by omega) (by omega)
    obtain ⟨post, ⟨ex⟩, unique⟩ := Live.succeeds (k := 237) (c := 135) (f := t_01da_c237)
      image fresh fork zero (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ⟨D, run⟩
    obtain ⟨-, st, magic, -⟩ := Sign.signed image fresh fork (.inl sel) ex (by have := ok.height; omega)
    exact ⟨post, ⟨ex⟩, magic, st, unique⟩
  · obtain ⟨pz, -, -, -⟩ := layout66 first off plen
    obtain ⟨o, ⟨D, rfl⟩, run⟩ := entry234_fwd (G := b.gasLeft - (134 + 74)) ok tx (version sel) fork sel first
      off plen hi span (by omega) (by omega)
    obtain ⟨post, ⟨ex⟩, unique⟩ := Live.succeeds (k := 234) (c := 134) (f := t_0246_c234)
      image fresh fork zero (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ⟨D, run⟩
    obtain ⟨-, st, magic, -⟩ := Sign.signed image fresh fork (.inr sel) ex (by have := ok.height; omega)
    exact ⟨post, ⟨ex⟩, magic, st, unique⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
