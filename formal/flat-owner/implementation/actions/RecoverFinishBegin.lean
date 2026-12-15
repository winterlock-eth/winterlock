import FlatV.RecoverFinishBase
import FlatV.RecoverFinishAdmit
import FlatV.RecoverFinishInstall
import FlatV.RecoverEntryRoot

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f p G : Nat} {tag : B256} {S : List B256}

/-- The new era and profile are admitted before the ordinary key
installation. Eligibility of the resulting manager follows from the
exact storage writes, without assuming any poststate test. -/
theorem finishBegin (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f (160+50000)) (size : M.size=f+24) (af : (f+24)%32=0)
    (high : f ≤ 76500) (outside : p+128 ≤ f) (plan : Reset.PlanAt s M p)
    (era : cdw s 36 < 2^64) (row : cdw s 68 < 2^128)
    (ok : Ready s b) (stack : S.length ≤ 9) (gas : 700000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+700000 ∧ m.size=f+2240+24 ∧
      Room m (f+2048) managerSpace ∧ CanManage s u (cdw s 68) ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (acceptFact s) :: Nat.toB256 (releaseFact s b) ::
        Nat.toB256 (priorValue s b) :: Nat.toB256 (Reset.priorRoot s b) :: Nat.toB256 p :: tag :: S) M G) t_1911_c137
        (.returned (St u S m g)) := by
  let P := fun o => ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+700000 ∧ m.size=f+2240+24 ∧
      Room m (f+2048) managerSpace ∧ CanManage s u (cdw s 68) ∧
      o = Outcome.returned (St u S m g)
  suffices Reaches prog s (St b (Nat.toB256 (acceptFact s) :: Nat.toB256 (releaseFact s b) ::
        Nat.toB256 (priorValue s b) :: Nat.toB256 (Reset.priorRoot s b) :: Nat.toB256 p :: tag :: S) M G) t_1911_c137 P by
    obtain ⟨_,⟨u,m,g,cost,sz,rm,mgr,rfl⟩,run⟩ := this
    exact ⟨u,m,g,cost,sz,rm,mgr,run⟩
  refine finishBase fork write room size af (by omega) outside plan era row (by omega) (by omega) ?_
  intro c m g sz space base same code cost
  refine finishAdmit fork write space sz (by omega) (by omega) (by omega) base era same
    (by omega) (by omega) ?_
  intro u m' g' sz' space' base' same' code' cost'
  have r : Room m' (f+160) (384+(1504+managerSpace)) :=
    ⟨space'.wf,space'.free,space'.low,by have := space'.high; unfold managerSpace; omega⟩
  refine rootInstall fork r sz' (by omega) (by omega) (by decide) (by omega)
    (by omega) base' (by wroom) (by omega) ?_
  intro m₂ g₂ spend sz₂ r₂ key
  obtain ⟨v,N,h,paid,sn,rn,mgr,run⟩ := finishInstall (S:=S) (G:=g₂) (tag:=tag)
    (plan:=Nat.toB256 p) fork write r₂ sz₂ (by omega) (by omega) (by omega) (by omega)
    key era row ok same' (fun a => (code' a).trans (code a)) (by omega) (by omega)
  exact ⟨_,⟨v,N,h,by omega,by omega,rn,mgr,rfl⟩,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Recover
