import FlatV.VoteReturn
import FlatV.VoteConfirm
import FlatV.VoteRights
import FlatV.VoteIndex

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {M : Mem} {f i G idx : Nat} {tag : B256}
    {S : List B256}

def proofArgs (s : Sevm) (idx i f : Nat) (tag : B256) (S : List B256) :=
  Nat.toB256 idx :: Nat.toB256 (i+128) :: Nat.toB256 i ::
    Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (Sign.proofLen s) ::
    Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: tag :: S

theorem verify (fork : CoveredFork s.benvStat.fork) (same : u.state = b.state)
    (ok : Ready s b idx) (frame : RowFrame M i 98000 (Sign.voter s b))
    (vote : Sign.VoteAt s M f (Sign.asked s) (Sign.voteNonce s))
    (outside : f+192 ≤ i) (hi : i+320 ≤ 2000)
    (size : M.size = i+320+30) (al : M.size%32=0)
    (stack : S.length ≤ 17) (gas : 3220000 ≤ G) :
    Reaches prog s (St u (proofArgs s idx i f tag S) M G) t_28f4_c51 (Returned S) := by
  have short : (proofArgs s idx i f tag S).length ≤ 29 := by unfold proofArgs; wroom
  obtain ⟨c,m,h,cost,state,sz,wf,fp,keep,statementRun⟩ :=
    confirm (G:=G-24) (tag:=Nat.toB256 10497)
      (S:=Nat.toB256 (i+128) :: Nat.toB256 10505 :: proofArgs s idx i f tag S)
      fork same ok frame vote outside hi size al
      (by unfold proofArgs; wroom) (by omega)
  have low := frame.lo
  have bound := Sign.index64 ok.kind ok.height ok.index
  obtain ⟨_,⟨v,N,g,j,_,charged,room,next,_,inside,align,high,_,rfl⟩,approvalRun⟩ :=
    approve (G:=h-21) (k:=i+128) (f:=i+320+1216) (idx:=idx) (tag:=Nat.toB256 10505)
      (S:=proofArgs s idx i f tag S) (M:=m)
      fork state (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) wf fp
      ((keep (i+128) (by omega) (by omega)).trans frame.id)
      ((keep (i+160) (by omega) (by omega)).trans frame.material)
      ((keep (i+256) (by omega) (by omega)).trans frame.height) ok.enabled ok.answer
      (by rw [toNat_toB256']; have := ok.cap; omega) bound (by have := ok.height; omega)
      (by omega) (by omega)
  rw [show G = G-24+24 by omega]
  unfold proofArgs
  fwalk 6
  fby rx_callRet rfl statementRun
  rw [show h = h-21+21 by omega]
  fwalk 5
  fby rx_callRet rfl approvalRun
  exact finish (i:=i) (idx:=idx) (f:=f) (tag:=tag) room (by omega) inside (by omega) align
    (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
