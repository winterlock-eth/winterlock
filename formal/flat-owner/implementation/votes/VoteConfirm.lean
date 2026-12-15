import FlatV.VotePack
import FlatV.VoteStatement
import FlatV.VoteReady

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {M : Mem} {f i G idx : Nat} {tag : B256}
    {S : List B256}

theorem confirm (fork : CoveredFork s.benvStat.fork) (same : u.state = b.state)
    (ok : Ready s b idx) (frame : RowFrame M i 98000 (Sign.voter s b))
    (vote : Sign.VoteAt s M f (Sign.asked s) (Sign.voteNonce s))
    (outside : f+192 ≤ i) (hi : i+320 ≤ 2000)
    (size : M.size = i+320+30) (al : M.size%32=0)
    (stack : S.length ≤ 29) (gas : 42000 ≤ G) :
    ∃ (c : Devm) (m : Mem) (g : Nat), G ≤ g+42000 ∧ c.state = b.state ∧
      m.size = i+320+1216+30 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 (i+320+1216) ∧
      Keeps M m (i+320) ∧
      SFunc.RunExact prog s (St u (Nat.toB256 f :: tag :: S) M G) t_078a_c82
        (.returned (St c (Nat.toB256 (Sign.signedDigest s b) :: S) m g)) := by
  have reached : Reaches prog s (St u (Nat.toB256 f :: tag :: S) M G) t_078a_c82
      (DigestOut b S G 42000 (i+320+1216) 30) := by
    refine pack fork size frame.room.wf frame.room.free vote.lo (by omega) hi (by omega)
      vote.row stack (by omega) ?_
    intro N g sz wf fp left
    exact statement fork sz wf fp (by have := vote.lo; omega) hi (by omega) ok.row same
      stack (by omega) left
  obtain ⟨_,⟨c,m,word,g,left,state,sz,wf,fp,rfl⟩,run⟩ := reached
  have room : Room M (i+320) (1536+0) :=
    ⟨frame.room.wf,frame.room.free,frame.room.low,by omega⟩
  obtain ⟨stackEq,_,keep,_⟩ := Sign.approval fork room (by omega) vote ok.row.width ok.kind
    (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have st : u.getStor = b.getStor := by
    funext a
    unfold Devm.getStor Devm.getAcct
    rw [same]
  rw [funext (sto_of_stor (congrFun st) s.currentTarget)] at stackEq
  have eq := (List.cons.inj stackEq).1
  subst word
  exact ⟨c,m,g,left,state,sz,wf,fp,keep,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
