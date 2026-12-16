import FlatV.ConfigBridge

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b raw : Devm} {g : Nat} {key : B256}

/-- Both branches append one `Configured` event at the member address.
The log result does not require the catalog representation. -/
theorem member_logs
    (image : s.code = runtime key) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = selector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.state = raw.state ∧
      post.error = none ∧ post.logs = b.logs ++ [configuredLog s (targetId s) (cdw s 228)] := by
  obtain ⟨post,exec,output,state,err,logs⟩ := forward (body := body) (ok := true) (raw := raw)
    image targetCode fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  change post.logs = b.logs ++ raw.logs at logs
  change post.state = raw.state at state
  have initial : (initDevm (child body s b g)).logs = [] := initDevm_logs fork.rules_stateGas_none
  obtain ⟨_,_,_,_,events⟩ := configure_logged (s := initSevm (child body s b g))
    (b := initDevm (child body s b g)) rfl ⟨rfl,rfl⟩ fork sel run.some
  refine ⟨post,exec,output,state,err,?_⟩
  rw [logs,events,initial,List.nil_append]
  rfl

/-- Profile configuration through the member uses the member domain. The codec
and the ledger are unchanged; only the catalog changes. The interpretation
obligations are those of `configure_bridge` for the delegated call. -/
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
      post.logs = b.logs ++ [configuredLog s (targetId s) (cdw s 228)] ∧
    ∃ (i : Inspection (initSevm (child body s b g)) (initDevm (child body s b g)) (actor s))
      (j : Inspection (initSevm (child body s b g)) raw (survivor s)) (u : Devm),
      u.getStor = b.getStor ∧ (∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x) ∧
    ∀ (c : Codec) (m : Agile.State) (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop),
    Context (initSevm (child body s b g)) (initDevm (child body s b g)) raw i j u c m e reads →
    ∃ k h, Agile.row m (actor s) = some (k,h) ∧ Agile.kind (scheme k.key) = false ∧
      modelDigest s c m h = configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s) ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m h) (survivor s) = some (next s m h) ∧
      Rep c reads (words s post) (next s m h) ∧
      Agile.manager (e.signing (action s m h)) (next s m h) (survivor s) = true := by
  obtain ⟨post,exec,output,state,err,logs⟩ :=
    member_logs image targetCode fork depth fresh bound gasWord gas paid sel run clean size budget
  obtain ⟨_,_,i,j,u,st,kept,bridge⟩ :=
    configure_bridge (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork sel run.some bound
  have hst : (initDevm (child body s b g)).state = b.state := rfl
  have same : words s post = words s raw := by
    unfold words
    rw [sto_state state]
  refine ⟨post,exec,output,err,logs,i,j,u,st,kept,?_⟩
  intro c m e reads ctx
  obtain ⟨k,h,found,reuse,digest,result,rep,manager⟩ := bridge c m e reads ctx
  refine ⟨k,h,found,reuse,?_,result,?_,manager⟩
  · exact digest.trans (configDigestWord_state hst)
  · rw [same]
    exact rep

end Blanc.Lift.FlatSafeOwner.Config
