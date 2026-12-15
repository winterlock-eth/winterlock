import FlatV.VoteValidateFront
import FlatV.VoteAllocate

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b : Devm}

/-- Both public entry points reach the same validation procedure. The
verifier can be justified at any state preserving storage and deployed
code across the optional call to the account's nonce getter. -/
theorem validate (fork : CoveredFork s.benvStat.fork)
    (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64)
    (hr : Sign.row s < 2^128) (hk : Sign.kind s ≤ 2) (cap : Sign.proofLen s ≤ 32768)
    (fits : Sign.start s + Sign.proofLen s ≤ Sign.size s)
    (digestEq : Sign.asked s = Sign.envelopeHash s (Sign.message s))
    (tx : Sign.kind s ≠ 2 → Sign.nonce s+1 < 2^256 ∧ NonceAnswer s b)
    (gas : 4000000 ≤ b.gasLeft) (bound : b.gasLeft < 2^256)
    (check : ∀ {u : Devm} {G : Nat}, Preserves b u → 3300000 ≤ G →
      CheckVote s u (if Sign.kind s = 2 then 450 else 770) G) :
    Validates s b := by
  intro M G tag S wf fp aligned lo hi stack paid less
  suffices run : Reaches prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) ::
      Nat.toB256 (Sign.asked s) :: tag :: S) M G) t_165b_c130 (Allocated S) by
    obtain ⟨_,⟨u,N,g,j,sp,l,h,a,left,rfl⟩,r⟩ := run
    exact ⟨u,N,g,j,sp,l,h,a,left,r⟩
  refine validateFront fork hp hs hr hk cap fits digestEq tx wf fp aligned lo hi stack
    (by omega) (by omega) ?_
  intro u m g pre fr a l h left
  obtain ⟨v,N,j,f,room,low,high,al,remain,r⟩ :=
    allocate (tag := tag) fork rfl fr a l h hr hk stack (by omega) (check pre left)
  exact ⟨_,⟨v,N,j,f,room,low,high,al,remain,rfl⟩,r⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
