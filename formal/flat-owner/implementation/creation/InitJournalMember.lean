import FlatV.InitJournalStep

namespace Blanc.Lift.FlatSafeOwner.Journal
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b raw : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {plans : Nat → Nat} {heads : Stamp.Heads}
  {j : External.Journal} {first : Reconcile.Plan} {g : Nat} {key : B256}

/-- A successful delegated mutation supplies the entire appended log batch
and the replay invariant over the resulting member storage. The next frame
can use Invariant.frame with the same chain and member. The member is the
45-byte proxy followed by its 32-byte first key, for any key. -/
theorem member_advance
    (image : s.code = FlatProxy.runtime key) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (prior : Invariant s first reads (words s b) c m plans heads j)
    (checks : All.Conditions (initSevm (child body s b g)) (initDevm (child body s b g))
      raw c m e reads)
    (selected : Selected (initSevm (child body s b g)) raw m plans heads) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.state = raw.state ∧
      post.error = none ∧ Result (initSevm (child body s b g)) (initDevm (child body s b g))
        raw first reads m e plans heads j (words s post) b.logs post.logs := by
  obtain ⟨post,exec,output,state,err,logs⟩ := forward (body := body) (ok := true) (raw := raw)
    image targetCode fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  change post.logs = b.logs ++ raw.logs at logs
  change post.state = raw.state at state
  have initial : (initDevm (child body s b g)).logs = [] := initDevm_logs fork.rules_stateGas_none
  have storage : post.getStor = raw.getStor := by
    funext a
    show (post.state.get a).stor = (raw.state.get a).stor
    rw [state]
  have same : words s post = words s raw := funext (sto_of_stor (congrFun storage) s.currentTarget)
  obtain ⟨a,r,t,c',batch,step,events,matchLogs,inv⟩ :=
    advance (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork bound run.some (prior.frame rfl) checks selected
  refine ⟨post,exec,output,state,err,a,r,t,c',batch,step,?_,matchLogs,?_⟩
  · rw [logs,events,initial,List.nil_append]
  rw [same]
  exact inv

end Blanc.Lift.FlatSafeOwner.Journal
