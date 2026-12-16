import FlatV.ResetBridge

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b raw : Devm} {g : Nat} {key : B256}

/-- Separation of the written words and the blank successor head identify the member's
four events: `Reset`, `Configured`, `Installed` and `Written`. -/
theorem member_logs
    (image : s.code = runtime key) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = selector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (sep : Separated (initSevm (child body s b g)))
    (blank : ∀ i, i < 2 → sto b s.currentTarget (rootHead s+i) = 0) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.state = raw.state ∧
      post.error = none ∧ newStamp s b ≠ 0 ∧ post.logs = b.logs ++ resetLogs s b := by
  obtain ⟨post,exec,output,state,err,logs⟩ := forward (body := body) (ok := true) (raw := raw)
    image targetCode fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  change post.logs = b.logs ++ raw.logs at logs
  change post.state = raw.state at state
  have initial : (initDevm (child body s b g)).logs = [] := initDevm_logs fork.rules_stateGas_none
  obtain ⟨auth,_,_,applied,_⟩ := reset (s := initSevm (child body s b g))
    (b := initDevm (child body s b g)) rfl ⟨rfl,rfl⟩ fork sel run.some
  have stored := effect auth applied sep blank
  refine ⟨post,exec,output,state,err,stored.stamp,?_⟩
  rw [logs,stored.logs,initial,List.nil_append]
  rfl

/-- A reset through the member uses the member domain, the plan and both signed
statements of the delegated call. The interpretation obligations are those of
`reset_bridge` for the delegated call. -/
theorem member_bridge
    (image : s.code = runtime key) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = selector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      Authorized (initSevm (child body s b g)) (initDevm (child body s b g)) ∧ ∃ u : Devm, Observed b u ∧
    ∀ (c : Codec) (m : Agile.State) (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop),
    Context (initSevm (child body s b g)) (initDevm (child body s b g)) u c m e reads →
    ∃ k h, Agile.row m (actor s) = some (k,h) ∧ Signer s b c m k h ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m) (heir s) = some (next s m) ∧
      Rep (nextCodec s b c) reads (words s post) (next s m) ∧
      Agile.manager (oracle e s m) (next s m) (heir s) = true ∧
      post.logs = b.logs ++ resetLogs s b := by
  obtain ⟨post,exec,output,state,err,logs⟩ := forward (body := body) (ok := true) (raw := raw)
    image targetCode fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  change post.logs = b.logs ++ raw.logs at logs
  change post.state = raw.state at state
  have initial : (initDevm (child body s b g)).logs = [] := initDevm_logs fork.rules_stateGas_none
  obtain ⟨auth,u,obs,bridge⟩ :=
    reset_bridge (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork sel run.some bound
  obtain ⟨_,_,_,applied,_⟩ := reset (s := initSevm (child body s b g))
    (b := initDevm (child body s b g)) rfl ⟨rfl,rfl⟩ fork sel run.some
  have same : words s post = words s raw := by
    unfold words
    rw [sto_state state]
  refine ⟨post,exec,output,err,auth,u,obs,?_⟩
  intro c m e reads ctx
  obtain ⟨k,h,found,sign,result,rep,manager⟩ := bridge c m e reads ctx
  have stored := effect auth applied ctx.sep ctx.blank
  refine ⟨k,h,found,⟨sign.release,sign.reusable,sign.distinct,sign.profile,sign.material,sign.height,
    sign.advance,sign.digest⟩,result,?_,manager,?_⟩
  · rw [same]
    exact rep
  · rw [logs,stored.logs,initial,List.nil_append]
    rfl

end Blanc.Lift.FlatSafeOwner.Reset
