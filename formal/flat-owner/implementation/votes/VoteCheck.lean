import FlatV.VoteVerify
import FlatV.VoteAllocateMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b : Devm} {M : Mem} {f G idx : Nat} {tag : B256}
    {S : List B256}

private theorem checkRow (fork : CoveredFork s.benvStat.fork)
    (ok : Ready s b idx) (room : Room M (f+192) (100000-192))
    (vote : Sign.VoteAt s M f (Sign.asked s) (Sign.voteNonce s))
    (size : M.size = f+192+30) (aligned : M.size%32=0)
    (high : f ≤ 1024) (stack : S.length ≤ 17) (gas : 3295000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 (Sign.proofLen s) :: Nat.toB256 (Sign.proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_25c6_c104 (Returned S) := by
  refine rights fork room vote ok.kind ok.row.width ok.row.era ok.row.epoch ok.allowed
    size aligned high (by omega) (by omega) ?_
  dsimp only
  intro c m g same paid sz frame vt
  obtain ⟨_,start,_⟩ := Sign.widths s b
  refine index fork (by omega) frame vt ok.kind ok.height start ok.index
    (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro h charged
  exact verify (f:=f) (tag:=tag) fork same ok frame vt (by omega) (by omega) sz
    (by omega) stack (by omega)

theorem check (fork : CoveredFork s.benvStat.fork) (ok : Ready s b idx)
    (gas : 3300000 ≤ G) : CheckVote s b (if Sign.kind s = 2 then 450 else 770) G := by
  intro m g t T cost room size vote short
  obtain ⟨_,⟨u,N,h,j,x,y,sp,l,hi,al,left,rfl⟩,run⟩ :=
    checkRow (G:=g) (tag:=t) fork ok room vote size
      (by rw [size]; split <;> decide) (by split <;> decide) short (by omega)
  exact ⟨u,N,h,j,x,y,sp,l,hi,al,left,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
