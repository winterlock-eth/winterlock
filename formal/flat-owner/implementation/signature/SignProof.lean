import FlatV.SignResult
import FlatV.SignRights
import FlatV.SignIndex

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

/-- No height premise is needed to derive permission or exclude a
message on a tree. The verifier takes a uint64, so its exact input
is stated for a computed index in range. -/
theorem signed_path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d)) :
    Envelope s b ∧ d.getStor = b.getStor ∧ Allowed s b ∧
      ∃ idx, Index s (voter s b) idx ∧ (idx < 2^64 → Accepted s b idx ∧ d.output = magic s) := by
  obtain ⟨env,st,u,_,_,_,_,_,_,same,room,vote,body,magic⟩ := envelope image fresh fork sel run
  have auth := rights fork room vote env.row env.kind body
  have store : sto u s.currentTarget = words s b :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  dsimp only at auth
  rw [store] at auth
  obtain ⟨nz,scope,mask,_,_,_,_,unchanged,outside,frame,atVote,p⟩ := auth
  obtain ⟨height,start,_⟩ := widths s b
  obtain ⟨idx,_,_,frame',vote',rule,p⟩ := Sign.index outside frame atVote env.kind height start p
  refine ⟨env,st,⟨nz,scope,mask⟩,idx,rule,fun small => ?_⟩
  obtain ⟨space,answer⟩ := checked fork env (unchanged.trans same) outside frame' vote' small p
  exact ⟨answer,magic space⟩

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
