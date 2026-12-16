import FlatV.TraceAdvance
import FlatV.InitInvariant

namespace Blanc.Lift.FlatSafeOwner.Signed
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b raw : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {g : Nat} {first : Reconcile.Plan} {key : B256}

open _root_.Blanc.Lift.Init.Member (Installed frame codec keyOf Away)

/-- The installed member starts the signed history with the initial book of the genesis plan:
its first manager is the key computed from the member's code. -/
theorem initial {msg : Msg} {post : Devm} {pk : Nat}
    (init : Installed msg post pk) (started : (frame msg).benvStat.time.toNat % 2^64 ≠ 0)
    (away : ∀ r q, reads r q → Away r q)
    (named : ∀ r q, reads r q → Agile.ident q = genesisId → q = .reusable genesisId) :
    Tracked (frame msg) post (firstPlan genesisId (keyOf pk)) reads (codec (frame msg) pk Edit.historyHead)
      (Agile.initial (firstPlan genesisId (keyOf pk))) :=
  All.SignedInvariant.initial (init.initial started away named)

/-- All historical signature evidence belongs to the delegated execution.
The state passed to the next call is the one returned by the proxy. The
member is the 45-byte proxy followed by its 32-byte first key, for any key. -/
theorem member (image : s.code = FlatProxy.runtime key) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (before : Tracked s b first reads c m)
    (checks : All.Conditions (initSevm (child body s b g)) (initDevm (child body s b g)) raw c m e reads)
    (pins : Management (initSevm (child body s b g)) (initDevm (child body s b g)) c m) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      All.Result (initSevm (child body s b g)) (initDevm (child body s b g)) post c m e reads ∧
      ∃ c' t, Tracked s post first reads c' t := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image targetCode fork depth fresh bound gasWord gas paid run clean size budget
  obtain ⟨result,c',t,after⟩ := advance (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork bound run.some before checks pins
  have st : post.getStor = raw.getStor := by
    funext a
    show (post.state.get a).stor = (raw.state.get a).stor
    rw [state]
  have eq : words s post = words s raw := funext (sto_of_stor (congrFun st) s.currentTarget)
  exact ⟨post,exec,output,err,result.transport st output,c',t,by rw [eq]; exact after.rep,
    after.run,after.history,after.bounded⟩

end Blanc.Lift.FlatSafeOwner.Signed
