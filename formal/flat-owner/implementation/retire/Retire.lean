import FlatV.RetireBody
import FlatV.RetireWrite
import FlatV.Layout

/-! Successful execution of the pinned runtime at the retireGroup selector.
The postcondition is about actual storage. It assumes no authorization
verdict and makes no claim yet about the verifier's input or answer. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm}

def slotOf (s : Sevm) (b : Devm) :=
  headSlot (sto b s.currentTarget 0 % 2^64) (cdw s 36)

structure Retired (s : Sevm) (b d : Devm) : Prop where
  signer : cdw s 4 < 2^128
  group : cdw s 36 < 2^64
  survivor : cdw s 100 < 2^128
  separate : cdw s 4 / 2^64 ≠ cdw s 36
  writes : Effect s b d (slotOf s b)

theorem retire_effect (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) : Retired s b d := by
  obtain ⟨b',_,_,_,_,_,raw,left,right,h1,h2,h3,main⟩ := dispatch image fresh fork sel run
  obtain ⟨sep,u,_,same,p⟩ := beforeWrites fork h2 h1 main
  have e := commitHead fork p
  have prior := same.trans left
  rw [sto_of_stor (congrFun prior), Nat.mod_eq_of_lt h2] at e
  exact ⟨h1,h2,h3,sep,e.transport prior right.symm⟩

open FlatProxy
open OwnerEvm.Proxy (Runs)

theorem member_retire {raw : Devm} {g : Nat}
    (image : s.code = runtime) (target : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧ Retired s b post := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image target fork depth fresh bound gasWord gas paid run clean size budget
  have effect := retire_effect (s := initSevm (child body s b g)) (b := initDevm (child body s b g)) rfl ⟨rfl,rfl⟩ fork sel run.some
  have same : raw.getStor = post.getStor := by
    funext a
    show (raw.state.get a).stor = (post.state.get a).stor
    rw [state]
  have e : Retired s b raw := ⟨effect.signer,effect.group,effect.survivor,effect.separate,
    by
      rcases effect.writes with ⟨h1,h2,h3,h4,h5,h6⟩
      exact ⟨h1,h2,h3,h4,h5,h6⟩⟩
  exact ⟨post,exec,output,err,e.signer,e.group,e.survivor,e.separate,e.writes.transport rfl same⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_effect
#print axioms Blanc.Lift.FlatSafeOwner.member_retire
