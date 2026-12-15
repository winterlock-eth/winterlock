import FlatV.VoteEntryMagic
import FlatV.VoteEntryBody

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

/-- Successful dispatch, ABI decoding, validation and magic-value return for the
32-byte input. Only the shared validator is delegated to the continuation. -/
theorem entry32 (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (zero : s.value = 0) (gas : 10000 ≤ b.gasLeft) (hi : s.data.length < 2^64)
    (sel : cdw s 0 / 2^224 = 0x1626ba7e) (off : cdw s 36 = 64)
    (span : Sign.pos s + Sign.size s ≤ s.data.length) (ok : Validates s b) :
    ∃ d, SProg.RunExact prog s b d ∧ d.output = Sign.magic s := by
  let G := b.gasLeft-517
  have pay : b.gasLeft = G+517 := by unfold G; omega
  have pos : Sign.pos s = 100 := by unfold Sign.pos slicePtr sliceWord; rw [off]; rfl
  obtain ⟨u,N,g,j,room,lo,high,a,left,body⟩ :=
    body32 (G := G) (tag := Nat.toB256 515) (S := [Nat.toB256 0x1626ba7e])
      fork sel (by decide) (by omega) (by omega) ok
  obtain ⟨d,r,out⟩ := emit (s := s) (b := u) (S := [Nat.toB256 0x1626ba7e]) (G := g)
    room lo high a (by decide) (by omega)
  refine ⟨d,⟨t_0000_c0,rfl,?_⟩,out⟩
  rw [St.self fresh.1 fresh.2,pay]
  refine dispatched (k := 177) (c := 90) (f := t_01f0_c177) fork zero
    (by omega) (by omega) sel (by decide +kernel) rfl ?_
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_callRet rfl (unpack32 fork (by wroom) hi off span) ?_
  owalk 2
  exact rx_callRet rfl body r

/-- Successful dispatch, ABI decoding, validation and magic-value return for the
66-byte input. Only the shared validator is delegated to the continuation. -/
theorem entry66 (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (zero : s.value = 0) (gas : 10000 ≤ b.gasLeft) (hi : s.data.length < 2^64)
    (sel : cdw s 0 / 2^224 = 0x20c13b0b)
    (first : cdw s 4 = 64) (off : cdw s 36 = 192) (plen : cdw s 68 = 66)
    (span : Sign.pos s + Sign.size s ≤ s.data.length) (ok : Validates s b) :
    ∃ d, SProg.RunExact prog s b d ∧ d.output = Sign.magic s := by
  let G := b.gasLeft-934
  have pay : b.gasLeft = G+934 := by unfold G; omega
  have pos : Sign.pos s = 228 := by unfold Sign.pos slicePtr sliceWord; rw [off]; rfl
  obtain ⟨u,N,g,j,room,lo,high,a,left,body⟩ :=
    body66 (G := G) (tag := Nat.toB256 515) (S := [Nat.toB256 0x20c13b0b])
      fork sel first (by decide) (by omega) (by omega) ok
  obtain ⟨d,r,out⟩ := emit (s := s) (b := u) (S := [Nat.toB256 0x20c13b0b]) (G := g)
    room lo high a (by decide) (by omega)
  refine ⟨d,⟨t_0000_c0,rfl,?_⟩,out⟩
  rw [St.self fresh.1 fresh.2,pay]
  refine dispatched (k := 178) (c := 112) (f := t_0234_c178) fork zero
    (by omega) (by omega) sel (by decide +kernel) rfl ?_
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_callRet rfl (unpack66 fork (by wroom) hi first off plen span) ?_
  owalk 2
  exact rx_callRet rfl body r

end Blanc.Lift.FlatSafeOwner.Live.Vote
