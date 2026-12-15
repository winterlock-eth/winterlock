import FlatV.ConfigAuthorize
import FlatV.ConfigBegin
import FlatV.ConfigRetire

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G id : Nat} {tag : B256} {S : List B256}

structure Authorized (s : Sevm) (b : Devm) : Prop where
  signer : cdw s 4 < 2^128
  hint : cdw s 292 < 2^128
  flag : cdw s 228 ≤ 1
  adapter : cdw s 36 < 2^160
  dependency : cdw s 100 < 2^160
  oneTime : cdw s 196 ≤ 1
  manager : Manager s b (Nat.toB256 (cdw s 4))
  live : words s b (mapSlot (targetId s) 6) % 256 = 0
  approved : Approved s b (issuerKey s b) (configHash s (words s b) (targetId s)) 260

def Changed (s : Sevm) (b d : Devm) :=
  words s d = wrRetire (targetId s) (words s b) ∧ Manager s d (Nat.toB256 (cdw s 292)) ∧
    d.logs = b.logs ++ [configuredLog s (targetId s)]

def Pending (s : Sevm) (b d : Devm) :=
  ∃ u a gas t tail, u.getStor = b.getStor ∧ a.getStor = d.getStor ∧
    u.logs = b.logs ∧ d.logs = a.logs ∧ Space u.memory 50000 ∧
    SFunc.RunCut prog s [] (St u (Nat.toB256 (targetId s) :: (args s ++ t :: tail)) u.memory gas)
      t_0590_c85 (.done (.returned a))

theorem path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ (cdw s 228 = 0 ∧ Changed s b d ∨ cdw s 228 = 1 ∧ Pending s b d) := by
  obtain ⟨_,_,_,t,tail,a,init,final,start,done,_,_,_,_,hs,sur,flag,space,body⟩ :=
    Config.dispatchFull image fresh sel run
  obtain ⟨mgr,live,ad,dep,ot,_,_,_,same,first,free,p⟩ :=
    beginConfig (tag := t) (S := tail) fork init space hs body
  obtain ⟨yes,u,_,st,second,left,p⟩ := authorize fork same free hs flag p
  have logs := second.trans (first.trans start)
  refine ⟨⟨hs,sur,flag,ad,dep,ot,mgr,live,yes⟩,?_⟩
  unfold args at p
  ow at p
  rcases ric_branch p with ⟨on,_,p⟩ | ⟨off,_,p⟩
  · onorm at on
    exact .inr ⟨by omega,u,a,_,t,tail,st,final,logs,done,left,p⟩
  onorm at off
  obtain ⟨writes,after,events⟩ := retire (id := targetId s) (tag := t) (S := tail) fork sur left p
  rw [logs] at events
  refine .inl ⟨by omega,?_,after.transport final.symm,done.trans events⟩
  unfold words
  rw [← funext (sto_of_stor (congrFun final) s.currentTarget),writes,
      funext (sto_of_stor (congrFun st) s.currentTarget)]

end Blanc.Lift.FlatSafeOwner.Config
