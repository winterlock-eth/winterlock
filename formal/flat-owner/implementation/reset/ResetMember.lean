import FlatV.ResetBridge

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b raw : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {g : Nat}

/-- Local separation and the unused successor head identify the plan,
first group digest and stamp in the member's four events. -/
theorem member_logs
    (image : s.code = FlatProxy.runtime) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = selector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (sep : Separated (initSevm (child body s b g)))
    (blank : ∀ i, i < 2 → words s b (rootHead s+i) = 0) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.state = raw.state ∧
      post.error = none ∧ newStamp s b ≠ 0 ∧
      post.logs = b.logs ++ resetEvents s (Edit.lookup s b 4).stamp (newStamp s b) (releaseFact s b) := by
  obtain ⟨post,exec,output,state,err,logs⟩ := forward (body := body) (ok := true) (raw := raw)
    image targetCode fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  change post.logs = b.logs ++ raw.logs at logs
  have initial : (initDevm (child body s b g)).logs = [] := initDevm_logs fork.rules_stateGas_none
  obtain ⟨auth,_,_,applied,_⟩ := reset (s := initSevm (child body s b g))
    (b := initDevm (child body s b g)) rfl ⟨rfl,rfl⟩ fork sel run.some
  have stored := effect auth applied sep blank
  refine ⟨post,exec,output,state,err,stored.stamp,?_⟩
  rw [logs,stored.logs,initial,List.nil_append]
  rfl

/-- The proxy preserves the plan, both signatures and the member domain. -/
theorem member_bridge
    (image : s.code = FlatProxy.runtime) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = selector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (ctx : Context (initSevm (child body s b g)) (initDevm (child body s b g)) c m e reads) :
    ∃ post k h, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      Agile.row m (actor s) = some (k,h) ∧ Signer s b c m k h ∧
      Agile.step e (domain s) m (action s m) (heir s) = some (next s m) ∧
      Rep (nextCodec s b c) reads (words s post) (next s m) ∧ Agile.manager e (next s m) (heir s) = true ∧
      post.logs = b.logs ++ resetEvents s (Edit.lookup s b 4).stamp (newStamp s b) (releaseFact s b) := by
  obtain ⟨post,exec,output,state,err,_,logs⟩ :=
    member_logs image targetCode fork depth fresh bound gasWord gas paid sel run clean size budget
      ctx.sep ctx.blank
  obtain ⟨k,h,found,sign,result,rep,manager⟩ :=
    reset_bridge (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork sel run.some ctx
  have same : words s post = words s raw := by
    have storage : post.getStor = raw.getStor := by
      funext a
      show (post.state.get a).stor = (raw.state.get a).stor
      rw [state]
    exact funext (sto_of_stor (congrFun storage) s.currentTarget)
  refine ⟨post,k,h,exec,output,err,found,⟨sign.release,sign.reusable,sign.distinct,
    sign.profile,sign.material,sign.height,sign.advance,sign.digest⟩,result,?_,manager,logs⟩
  rw [same]
  exact rep

end Blanc.Lift.FlatSafeOwner.Reset
