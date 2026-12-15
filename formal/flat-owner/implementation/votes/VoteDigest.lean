import FlatV.VoteDigestDomain
import FlatV.VoteDigestMessage
import FlatV.VoteDigestTx

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Construct the caller-bound Safe digest for either envelope layout.
The forward walk proves resource bounds. The existing inverse proof
identifies the resulting word and the allocator's exact free pointer. -/
theorem digest {message : Bool} (fork : CoveredFork s.benvStat.fork)
    (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64)
    (fits : (if message then 96 else 384) ≤ Sign.size s)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (aligned : M.size%32=0)
    (lo : 96 ≤ M.size) (hi : M.size ≤ 256) (stack : S.length ≤ 24) (gas : 20000 ≤ G) :
    let free := if message then 450 else 738
    ∃ (m : Mem) (gas : Nat), G ≤ gas+20000 ∧ gas ≤ G ∧ Room m free 100000 ∧ m.size%32=0 ∧
      free ≤ m.size ∧ m.size ≤ free+63 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) ::
        Nat.toB256 (if message then 1 else 0) :: Nat.toB256 (Sign.account s) :: tag :: S) M G)
        t_2436_c146 (.returned (St b (Nat.toB256 (Sign.envelopeHash s message) :: S) m gas)) := by
  refine digestReturn hp hs wf fp ?_
  refine digestDomain fork wf fp aligned lo hi stack (by omega) ?_
  intro m g hash paid upper mw size free
  fpay 10
  cases message
  · fby rx_bz rfl
    exact digestTx fork hs fits size mw free stack (by omega) (by omega) (by omega)
  · fby rx_bs (by decide)
    exact digestMessage fork hp hs fits size mw free stack (by omega) (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
