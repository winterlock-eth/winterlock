import FlatV.RegistryVote

namespace Blanc.Lift.FlatSafeOwner.Reach
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b raw : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {heads : Nat → Nat → Prop} {g : Nat} {first : Reconcile.Plan}
  {key : B256}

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
    (before : Reach s b first reads heads c m)
    (registry : Registry s b reads)
    (protect : Protect (initSevm (child body s b g)) (initDevm (child body s b g)) reads)
    (checks : All.Conditions (initSevm (child body s b g)) (initDevm (child body s b g)) raw c m e reads)
    (layout : FutureLayout (initSevm (child body s b g)) (initDevm (child body s b g)) heads)
    (pins : Signed.Management (initSevm (child body s b g)) (initDevm (child body s b g)) c m) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      All.Result (initSevm (child body s b g)) (initDevm (child body s b g)) post c m e reads ∧
      Registry s post reads ∧ ∃ c' t, Reach s post first reads heads c' t := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image targetCode fork depth fresh bound gasWord gas paid run clean size budget
  have pre : Reach (initSevm (child body s b g)) (initDevm (child body s b g)) first reads heads c m :=
    ⟨before.signed,before.tags,before.unused⟩
  obtain ⟨result,c',t,after⟩ := Reach.advance (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork bound run.some pre (fun _ _ _ => checks) pins layout
  have st : post.getStor = raw.getStor := by
    funext a
    show (post.state.get a).stor = (raw.state.get a).stor
    rw [state]
  have eq : words s post = words s raw := funext (sto_of_stor (congrFun st) s.currentTarget)
  have active := Registry.post (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork bound run.some checks protect ⟨registry.registered⟩ result
  have observed : Registry s raw reads := ⟨active.registered⟩
  exact ⟨post,exec,output,err,result.transport st output,observed.stable st,c',t,⟨by rw [eq]; exact after.signed.rep,
    after.signed.run,after.signed.history,after.signed.bounded⟩,by rw [eq]; exact after.tags,
    by rw [eq]; exact after.unused⟩

end Blanc.Lift.FlatSafeOwner.Reach
