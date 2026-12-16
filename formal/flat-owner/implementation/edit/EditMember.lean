import FlatV.EditLsf

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open FlatProxy
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b raw : Devm} {g : Nat} {key : B256}

/-- The delegated model step uses the member's address, call data and storage. Only the ghost
registration stamp function advances in the codec. The checked state `o` is the delegated frame's
(`edit_bridge`). -/
theorem member_bridge
    (image : s.code = FlatProxy.runtime key) (targetCode : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = selector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      ∃ o, Alike o (initDevm (child body s b g)) ∧ ∀ c m e reads,
        Context (initSevm (child body s b g)) (initDevm (child body s b g)) raw o c m e reads →
        ∃ k h, Agile.row m (actor s) = some (k,h) ∧ Agile.kind (scheme k.key) = false ∧
          keyBytes (replacement s post) = editKeyBytes s ∧
          Deadline.step e (domain s) s.benvStat.time.toNat m (action s post m h) (survivor s) =
            some (updated s post m h) ∧
          Rep (nextCodec s c m k h (replacement s post)) reads (words s post) (updated s post m h) ∧
          Agile.manager e.votes (updated s post m h) (survivor s) = true := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image targetCode fork depth fresh bound gasWord gas paid run clean size budget
  obtain ⟨o,alike,bridge⟩ :=
    edit_bridge (s := initSevm (child body s b g)) (b := initDevm (child body s b g))
      rfl ⟨rfl,rfl⟩ fork sel run.some bound
  have same : words s post = words s raw := by
    have storage : post.getStor = raw.getStor := by
      funext a
      show (post.state.get a).stor = (raw.state.get a).stor
      rw [state]
    exact funext (sto_of_stor (congrFun storage) s.currentTarget)
  have look : lookup s post 36 = lookup s raw 36 := lookup_state state 36
  have ins : installed s post = installed s raw := by
    unfold installed
    rw [look]
  refine ⟨post,exec,output,err,o,alike,fun c m e reads ctx => ?_⟩
  obtain ⟨k,h,found,reuse,bytes,step,rep,mgr⟩ := bridge c m e reads ctx
  refine ⟨k,h,found,reuse,?_⟩
  rw [same]
  unfold action updated changeRequest replacement
  rw [ins]
  exact ⟨bytes,step,rep,mgr⟩

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.member_bridge
