import FlatV.SignBridge

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b raw : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {g : Nat} {key : B256}

/-- A successful delegated execution returns the matching magic word,
preserves member storage and counts a vote in the member domain. The nonce
observation belongs to the delegated frame where the call was issued. -/
theorem member_bridge
    (image : s.code = FlatProxy.runtime key) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : Selector s)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (ctx : Context (initSevm (child body s b g)) (initDevm (child body s b g)) c m e) :
    ∃ post k h, Runs 0 s b (.ok post) ∧ post.output = magic s ∧ post.error = none ∧
      post.getStor = b.getStor ∧ Envelope (initSevm (child body s b g)) (initDevm (child body s b g)) ∧
      Agile.row m (signer s) = some (k,h) ∧ modelDigest s c m h = signedDigest s b ∧
      Agile.base e (FlatSafeOwner.domain s) m (demand s) (request s m h) = true := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image targetCode fork depth fresh bound gasWord gas paid run clean size budget
  obtain ⟨env,st,word,k,h,found,digest,accept⟩ :=
    signed_bridge (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork sel run.some ctx
  have storage : post.getStor = raw.getStor := by
    funext a
    show (post.state.get a).stor = (raw.state.get a).stor
    rw [state]
  exact ⟨post,k,h,exec,output.trans word,err,storage.trans st,env,found,digest,accept⟩

end Blanc.Lift.FlatSafeOwner.Sign
