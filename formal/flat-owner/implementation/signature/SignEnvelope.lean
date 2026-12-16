import FlatV.SignCheck
import FlatV.SignNonce
import FlatV.SignVoteMemory
import FlatV.Select

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

def Selector (s : Sevm) := cdw s 0 / 2^224 = 0x1626ba7e ∨ cdw s 0 / 2^224 = 0x20c13b0b

structure Envelope (s : Sevm) (b : Devm) : Prop where
  ptr : pos s < 2^65
  length : size s < 2^64
  span : pos s + size s ≤ s.data.length
  legacy : cdw s 0 / 2^224 = 0x20c13b0b →
    (sliceLen s 4).toNat = 66 ∧ (slicePtr s 4).toNat + 66 ≤ s.data.length ∧ From14 s b
  row : Sign.row s < 2^128
  kind : Sign.kind s ≤ 2
  limit : proofLen s ≤ 32768
  proof : start s + proofLen s ≤ size s
  digest : asked s = envelopeHash s (message s)
  nonceCheck : Sign.kind s ≠ 2 → nonce s + 1 < 2^256 ∧
    ∃ call, call.getStor = b.getStor ∧ NonceReply s call

/-- A successful execution checks the caller-bound Safe hash and, for
transactions, the first word of the caller's nonce response. -/
theorem envelope (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d)) :
    Envelope s b ∧ d.getStor = b.getStor ∧
    ∃ u f m gas t tail after, u.getStor = b.getStor ∧ CodeKept b u ∧
      Room m (f+192) (100000-192) ∧ VoteAt s m f (asked s) (voteNonce s) ∧
      SFunc.Run prog s (St u (Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
        Nat.toB256 f :: t :: tail) m gas) t_2bf7_c137 (.returned after) ∧
      (Space after.memory 32 → d.output = magic s) := by
  obtain ⟨base,_,_,_,_,_,same,kept,init,body,hp,hs,span,legacy,magic⟩ :=
    Sign.dispatch image fresh fork sel run
  obtain ⟨hr,hk,cap,len,digest,_,_,left,p⟩ := check (init _ (by decide)) hp hs body
  obtain ⟨reply,u,_,_,st,kept',space,p⟩ := nonceGuard fork left hp p
  obtain ⟨f,m,g,t,tail,a,room,vote,verify,ret⟩ := makeVote fork space hr hk p
  refine ⟨⟨hp,hs,span,legacy,hr,hk,cap,len,digest,fun tx =>
    ⟨(reply tx).1,base,same,(reply tx).2⟩⟩,Routes.view_storage image fresh fork run ?_,
    u,f,m,g,t,tail,a,st.trans same,kept.trans kept',room,vote,verify,fun h => magic (ret h)⟩
  rcases sel with h|h <;> rw [h] <;> decide

end Blanc.Lift.FlatSafeOwner.Sign
