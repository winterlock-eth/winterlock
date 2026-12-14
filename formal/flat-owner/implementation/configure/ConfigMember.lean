import FlatV.ConfigBridge

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b raw : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {g : Nat}

/-- Profile configuration through the member uses the member domain.
The codec and the ledger are unchanged. Only the catalog changes. -/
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
    (ctx : Context (initSevm (child body s b g)) (initDevm (child body s b g)) raw c m e reads) :
    ∃ post k h, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      Agile.row m (actor s) = some (k,h) ∧ Agile.kind (scheme k.key) = false ∧
      modelDigest s c m h = configHash s (words s b) (targetId s) ∧
      Agile.step e (domain s) m (action s m h) (survivor s) = some (next s m) ∧
      Rep c reads (words s post) (next s m) ∧ Agile.manager e (next s m) (survivor s) = true := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image targetCode fork depth fresh bound gasWord gas paid run clean size budget
  obtain ⟨k,h,found,reuse,digest,result,rep,manager⟩ :=
    configure_bridge (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork sel run.some ctx
  have same : words s post = words s raw := by
    have storage : post.getStor = raw.getStor := by
      funext a
      show (post.state.get a).stor = (raw.state.get a).stor
      rw [state]
    exact funext (sto_of_stor (congrFun storage) s.currentTarget)
  refine ⟨post,k,h,exec,output,err,found,reuse,digest,result,?_,manager⟩
  rw [same]
  exact rep

end Blanc.Lift.FlatSafeOwner.Config
