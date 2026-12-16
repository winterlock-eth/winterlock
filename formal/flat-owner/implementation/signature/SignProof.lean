import FlatV.SignResult
import FlatV.SignRights
import FlatV.SignIndex

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

/-- No height premise is needed to derive permission, exclude a message on a tree, or get the
verifier's acceptance: the index is passed to `_verify` as computed (the uint64 encoding is
`Accepted`'s business). -/
theorem signed_path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d)) :
    Envelope s b ∧ d.getStor = b.getStor ∧ Allowed s b ∧
      ∃ idx, Index s (voter s b) idx ∧ (idx < 2^64 → Accepted s b idx ∧ d.output = magic s) := by
  obtain ⟨env,st,u,f,m,gas,t,tail,after,same,kept,room,vote,body,magic⟩ := envelope image fresh fork sel run
  have auth := rights fork room vote env.row env.kind body
  dsimp only at auth
  obtain ⟨nz,scope,mask,c,x,y,fe,m',gas',sc,frame,atVote,p⟩ := auth
  obtain ⟨_,_,height,start⟩ := rowView_widths s u (row s)
  obtain ⟨idx,_,_,frame',vote',rule,p⟩ := Sign.index frame atVote env.kind height start p
  obtain ⟨space,answer⟩ := checked fork env.row env.kind same kept sc frame' vote' p
  obtain ⟨_,_,fstart,fheight,_⟩ := rowView_stored (s := s) (z := row s) same
  refine ⟨env,st,allowed_keep same ⟨nz,scope,mask⟩,idx,?_,fun _ => ⟨answer,magic space⟩⟩
  unfold Index voter
  rw [← fstart, ← fheight]
  exact rule

theorem signed (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (height : (voter s b).height ≤ 64) :
    Envelope s b ∧ d.getStor = b.getStor ∧ d.output = magic s ∧ Allowed s b ∧
      ∃ idx, idx < 2^64 ∧ Index s (voter s b) idx ∧ Accepted s b idx := by
  obtain ⟨env,st,auth,idx,h,post⟩ := signed_path image fresh fork sel run
  have small := index64 env.kind height h
  exact ⟨env,st,(post small).2,auth,idx,small,h,(post small).1⟩

theorem tree_transaction (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (tree : (voter s b).height ≠ 0) :
    kind s < 2 ∧ (voter s b).start ≤ nonce s ∧ nonce s - (voter s b).start < 2^((voter s b).height-1) ∧
      nonce s + 1 < 2^256 ∧ ∃ call, call.getStor = b.getStor ∧ NonceReply s call := by
  obtain ⟨env,_,_,_,h,_⟩ := signed_path image fresh fork sel run
  rcases h with ⟨zero,_⟩ | ⟨_,tx,start,limit,_⟩
  · contradiction
  exact ⟨by have := env.kind; omega,start,limit,env.nonceCheck tx⟩

end Blanc.Lift.FlatSafeOwner.Sign
