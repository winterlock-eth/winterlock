import FlatV.ViewApprovalArgs
import FlatV.ViewDigest
import FlatV.VotePack

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G start : Nat} {tag : B256} {S : List B256}

def approvalDigestSelector : Nat := 0x22468e48

/-- All six words are caller inputs. The selector does not restrict the
kind to the values used in a signature envelope. -/
def approvalHash (s : Sevm) (w : Nat → Nat) :=
  statementWord (domainWord s (w 1)) 6 (cdw s 4) (lookupData w (cdw s 4)).stamp
    (Hk (be 32 (cdw s 4) ++ be 32 (cdw s 36) ++ be 32 (cdw s 68) ++
      be 32 (cdw s 100) ++ be 32 (cdw s 132) ++ be 32 (cdw s 164)))

private theorem approvalCall (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 544) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 320)
    (actor : cdw s 4 < 2^128) (stack : S.length ≤ 4) (gas : 49000 ≤ G) (spent : start ≤ G+3000) :
    Reaches prog s (St b (Nat.toB256 2064 :: Nat.toB256 544 ::
      Nat.toB256 (cdw s 4) :: Nat.toB256 6 :: Nat.toB256 2091 :: Nat.toB256 0 ::
      Nat.toB256 128 :: tag :: S) M G) (.callNext 123 t_082b_c6)
      (GrantOut b S start 42000 1536 0 10000) := by
  obtain ⟨_,⟨e,offset,u,m,word,g,left,state,sz,wm,fm,rfl⟩,call⟩ :=
    Views.digestBody (f:=320) (n:=192) (z:=cdw s 4) (op:=6) (tag:=Nat.toB256 2091)
      (G:=G-8) (b:=b) (before:=b) (S:=Nat.toB256 0 :: Nat.toB256 128 :: tag :: S)
      fork size wf fp (by decide) (by decide) (by omega) (by decide) (by decide) actor rfl
      (by wroom) (by omega)
  refine ⟨_,⟨e,offset,u,m,word,g-19,by omega,state,sz,wm,fm,rfl⟩,?_⟩
  rw [show G = G-8+8 by omega]
  refine rx_callRet rfl call ?_
  rw [show g = g-19+19 by omega]
  owalk 5
  rw [Nat.add_sub_cancel]
  exact rx_ret

private theorem approvalRun (fork : CoveredFork s.benvStat.fork)
    (vote : VoteArgs s M) (actor : cdw s 4 < 2^128) (stack : S.length ≤ 4) (gas : 52000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 128 :: tag :: S) M G) t_078a_c82
      (GrantOut b S G 42000 1536 0 10000) := by
  refine Vote.packAt (i:=320) (pad:=0) (by decide) fork vote.size vote.room.wf vote.room.free
    (by decide) (by decide) (by decide) (by decide) vote.row (by omega) (by omega) ?_
  intro m g size wf fp paid
  exact approvalCall fork size wf fp actor stack (by omega) paid

theorem approvalDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 196 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (account : cdw s 36 < 2^160)
    (flag : cdw s 100 ≤ 1) (kind : cdw s 164 < 2^8)
    (sel : cdw s 0 / 2^224 = approvalDigestSelector) (gas : 53300 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (approvalHash s (words s b))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 179) (cost := 134) (f := t_0247_c179) image fresh fork value
    (by omega) hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  refine Reaches.pay 584 (by omega) fun g _ => ?_
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  obtain ⟨M,vote,decode⟩ := approvalArgs (G:=g+12) (b:=b) (tag:=Nat.toB256 597)
    (S:=[Nat.toB256 482,Nat.toB256 approvalDigestSelector]) fork (by decide) lo hi
    actor account flag kind startSize startRoom.wf startRoom.free
  fby rx_callRet rfl decode
  fwalk 2
  obtain ⟨_,⟨e,offset,v,m,word,h,paid,_,sz,wm,fm,rfl⟩,run⟩ :=
    approvalRun (G:=g) (b:=b) (S:=[Nat.toB256 approvalDigestSelector]) (tag:=Nat.toB256 482)
      fork vote actor (by decide) (by omega)
  obtain ⟨_,_,_,room,_,body,sub,_,stack⟩ := Sign.encodeWords (f:=128) fork vote.room
    (by decide) (by decide) vote.row vote.account vote.digest vote.message vote.nonce vote.kind
    actor account flag kind (_root_.Blanc.Lift.Init.Member.erase_exact run)
  obtain ⟨digest,_,_⟩ := Sign.statementAt fork actor room sub
  rw [body,toNat_toB256',Nat.mod_eq_of_lt (cdw_lt s 132)] at digest
  have := (List.cons.inj (stack _ digest)).1
  subst word
  fby rx_callRet rfl run
  exact returnDigest wm sz fm (by omega) (by omega) (by omega) (by decide) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
