import FlatV.EditBridge

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b raw : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {g : Nat}

/-- The delegated model step uses the member's address, call data and
storage. Only the ghost registration stamp function advances in the codec. -/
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
      keyBytes (replacement s post) = editKeyBytes s ∧
      Agile.step e (domain s) m (action s post m h) (survivor s) = some (updated s post m h) ∧
      Rep (nextCodec s c m k h (replacement s post)) reads (words s post) (updated s post m h) ∧
      Agile.manager e (updated s post m h) (survivor s) = true := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image targetCode fork depth fresh bound gasWord gas paid run clean size budget
  obtain ⟨k,h,found,reuse,bytes,step,rep,mgr⟩ :=
    edit_bridge (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork sel run.some ctx
  have same : words s post = words s raw := by
    have storage : post.getStor = raw.getStor := by
      funext a
      show (post.state.get a).stor = (raw.state.get a).stor
      rw [state]
    exact funext (sto_of_stor (congrFun storage) s.currentTarget)
  have atRow : row s post (mapSlot (cdw s 36) 3) = row s raw (mapSlot (cdw s 36) 3) :=
    funext fun i => congrFun same _
  refine ⟨post,k,h,exec,output,err,found,reuse,?_⟩
  rw [same]
  unfold action packet updated changeRequest replacement installed
  rw [atRow]
  exact ⟨bytes,step,rep,mgr⟩

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.member_bridge
