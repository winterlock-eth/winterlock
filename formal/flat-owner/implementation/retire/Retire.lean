import FlatV.RetireBody
import FlatV.RetireWrite
import FlatV.Layout

/-! Successful execution of the pinned runtime at the retireGroup selector.
Derive both the storage result and the compiled checks. Interpretation
of the memory observations is separate from the execution proof. -/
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

structure Checks (s : Sevm) (b d : Devm) : Prop where
  issuer : Manager s b (Nat.toB256 (cdw s 4))
  proof : Signed s b (cdw s 4) (cdw s 36) (proofPtr s) (proofLen s)
  survivor : Manager s d (Nat.toB256 (cdw s 100))

theorem retire_checked (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) : Retired s b d ∧ Checks s b d := by
  obtain ⟨b',_,_,_,_,raw,left,right,h1,h2,h3,room,main⟩ := dispatch image fresh fork sel run
  obtain ⟨sep,issuer,proof,u,_,same,space,p⟩ := beforeWrites ⟨128,room⟩ fork h2 h1 main
  obtain ⟨e,survivor⟩ := commitHead h3 space fork p
  have prior := same.trans left
  rw [sto_of_stor (congrFun prior), Nat.mod_eq_of_lt h2] at e
  exact ⟨⟨h1,h2,h3,sep,e.transport prior right.symm⟩,
    issuer.transport left.symm,proof.transport left.symm,survivor.transport right⟩

theorem retire_effect (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) : Retired s b d :=
  (retire_checked image fresh fork sel run).1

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
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      Retired s b post ∧ Checks (initSevm (child body s b g)) b post := by
  obtain ⟨_,post,exec,output,state,err⟩ :=
    member_run image target fork depth fresh bound gasWord gas paid run clean size budget
  obtain ⟨effect,checks⟩ := retire_checked (s := initSevm (child body s b g)) (b := initDevm (child body s b g)) rfl ⟨rfl,rfl⟩ fork sel run.some
  have same : raw.getStor = post.getStor := by
    funext a
    show (raw.state.get a).stor = (post.state.get a).stor
    rw [state]
  have e : Retired s b raw := ⟨effect.signer,effect.group,effect.survivor,effect.separate,
    by
      rcases effect.writes with ⟨h1,h2,h3,h4,h5,h6⟩
      exact ⟨h1,h2,h3,h4,h5,h6⟩⟩
  exact ⟨post,exec,output,err,⟨e.signer,e.group,e.survivor,e.separate,e.writes.transport rfl same⟩,
    checks.issuer.transport rfl,checks.proof.transport rfl,checks.survivor.transport same.symm⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_checked
#print axioms Blanc.Lift.FlatSafeOwner.retire_effect
#print axioms Blanc.Lift.FlatSafeOwner.member_retire
