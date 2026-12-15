import FlatV.ResetPath
import FlatV.ResetFacts
import FlatV.ResetInstall
import FlatV.ResetBegin
import FlatV.EditSurvivor

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d initial : Devm}

def Applied (s : Sevm) (b d : Devm) :=
  let w := beginWords s (words s b)
  Installed s d w (lookup s b 4).stamp (releaseFact s b) (acceptFact s) (priorRoot s b)
    (b.logs ++ beginEvents s (w 0 % 2^64) (w 1))

theorem reset (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ releaseFact s b ≠ 0 ∧ acceptFact s ≠ 0 ∧ Applied s b d ∧
      Manager s d (Nat.toB256 (cdw s 68)) := by
  obtain ⟨auth,_,_,_,f,_,_,_,init,final,start,done,room,issuer,p⟩ := path image fresh fork sel run
  obtain ⟨rel,acc,c,_,_,_,_,_,st,quiet,space,plan,a⟩ := facts fork init auth.signer room issuer p
  obtain ⟨run,complete⟩ := a
  obtain ⟨v,_,_,written,admission,free,copy,p⟩ :=
    beginPlan fork space (by omega) plan auth.era auth.row run
  obtain ⟨_,_,⟨wf,fp,lo,hi⟩,_,root,p⟩ := rootInstall (u := 49616) copy free (by omega) p
  obtain ⟨installed,left⟩ := Reset.install (free := f+384+160+384) fork auth.row
    ⟨wf,fp,lo,by unfold managerSpace; omega⟩ (by omega) (by omega) root p
  obtain ⟨after,silent,mgr⟩ := complete left auth.row
  have post := final.symm.trans after
  refine ⟨auth,rel,acc,?_,mgr.transport final.symm⟩
  have eq : words s v = beginWords s (words s b) := by
    unfold words
    rw [written,funext (sto_of_stor (congrFun st) s.currentTarget)]
  rw [eq] at installed
  obtain ⟨u,head,nz,key,events⟩ := installed
  refine ⟨u,head,nz,key.transport post,?_⟩
  have observed : sto v s.currentTarget = beginWords s (words s b) := eq
  rw [done,silent,events,admission,observed,quiet,start]

theorem final_manager (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) : CheckedManager s d 68 := by
  obtain ⟨auth,_,_,_,manager⟩ := reset image fresh fork sel run
  exact manager_checked fork auth.row manager

end Blanc.Lift.FlatSafeOwner.Reset
