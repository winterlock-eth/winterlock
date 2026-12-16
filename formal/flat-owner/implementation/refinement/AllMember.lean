import FlatV.AllMain

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b raw : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {g : Nat} {key : B256}

/-- The selected implementation executes in the member domain. Its
observations are made in the delegated frame and its conclusions hold
for the storage and output returned by the proxy. The member is the
45-byte proxy followed by its 32-byte first key, for any key. -/
theorem member_refines
    (image : s.code = FlatProxy.runtime key) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft)
    (ctx : Sound (initSevm (child body s b g)) (initDevm (child body s b g)) raw c m e reads) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      Result (initSevm (child body s b g)) (initDevm (child body s b g)) post c m e reads := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image targetCode fork depth fresh bound gasWord gas paid run clean size budget
  have result := refines (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
    rfl ⟨rfl,rfl⟩ fork bound ctx run.some
  refine ⟨post,exec,output,err,result.transport ?_ output⟩
  funext a
  show (post.state.get a).stor = (raw.state.get a).stor
  rw [state]

end Blanc.Lift.FlatSafeOwner.All
