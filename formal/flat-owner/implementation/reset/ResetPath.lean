import FlatV.ResetGuard
import FlatV.ResetAccept

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d initial : Devm}

structure Authorized (s : Sevm) (b : Devm) : Prop where
  signer : cdw s 4 < 2^128
  power : Power s b
  advance : words s b 0 % 2^64 < cdw s 36
  era : cdw s 36 < 2^64
  distance : cdw s 36 - words s b 0 % 2^64 ≤ 2^32
  row : cdw s 68 < 2^128
  material : cdw s 132 ≠ 0
  reusable : words s b (mapSlot (cdw s 100) 4 + 5) % 256 = 0
  distinct : (lookup s b 4).id ≠ cdw s 100 ∨ (lookup s b 4).material ≠ cdw s 132
  release : Released s b
  acceptance : Consented s b

/-- Both signatures are checked against the old state. RECOVER skips
only the issuer manager check. It still needs an active signing key. -/
theorem path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ ∃ u i gas f t tail after, u.getStor = b.getStor ∧ after.getStor = d.getStor ∧
      u.logs = b.logs ∧ d.logs = after.logs ∧
      Room u.memory f 110000 ∧ IssuerAt s b u.memory i f ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 i :: (args s ++ t :: tail)) u.memory gas)
        t_0c8b_c94 (.done (.returned after)) := by
  obtain ⟨base,_,_,t,tail,after,init,final,start,done,hs,space,body⟩ := Reset.dispatch image fresh sel run
  obtain ⟨power,a,i,_,_,same,l1,loaded,p⟩ := issuer fork hs space body
  obtain ⟨⟨advance,era,distance⟩,mat,reuse,diff,u,_,_,st,l2,key,p⟩ := guard fork loaded p
  have before : a.getStor = b.getStor := same.trans init
  have eq : sto a s.currentTarget = words s b := funext (sto_of_stor (congrFun before) s.currentTarget)
  rw [eq] at advance distance reuse
  unfold lookup at diff
  rw [eq] at diff
  have initialKey := Loaded.transport (s := s) (i := i) key before.symm
  obtain ⟨release,v,_,_,sv,l3,free,issuer,p⟩ := Reset.release fork (st.trans before) hs initialKey p
  obtain ⟨consent,_,hr,w,g,f,sw,l4,left,source,p⟩ := accept fork sv hs free issuer p
  have logs := l4.trans (l3.trans (l2.trans (l1.trans start)))
  refine ⟨⟨hs,?_,advance,era,distance,hr,mat,reuse,diff,release,consent⟩,w,i,g,f,t,tail,after,sw,final,logs,done,left,source,p⟩
  rcases power with recover|manage
  · left
    unfold lookup at recover ⊢
    rw [funext (sto_of_stor (congrFun init) s.currentTarget)] at recover
    exact recover
  exact .inr (manage.transport init.symm)

/-- The compiled reset path enforces the finite era rule with no assumptions
about the releasing credential or the behavior of either verifier. -/
theorem bounded_step (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Flat.Reconcile.Bounded.Step (words s b 0 % 2^64) (cdw s 36) := by
  have auth := (path image fresh fork sel run).1
  exact ⟨auth.advance, auth.era, auth.distance⟩

end Blanc.Lift.FlatSafeOwner.Reset
