import FlatV.ConfigAuthorize

/-! The common tail of `configure` (joins 5 and 6): `_manager(survivor)` on the written
state and `emit Configured(id, enable)`. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `Configured(bytes32 indexed id, bool enabled)`. -/
def configuredLog (s : Sevm) (id enable : Nat) : Log :=
  ⟨s.currentTarget,[Nat.toB256 0xb7721e1c0852071bdcdd95e30196992e6e6e52625ec32e4b8c43ef956f5135a7,
    Nat.toB256 id],(Nat.toB256 enable).toBytes⟩

theorem finish {id survivor enable f n : Nat} {sg signer : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (managerSpace + (32+n))) (hv : survivor < 2^128) (he : enable < 2)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 5709 :: Nat.toB256 survivor :: Nat.toB256 1598 ::
      Nat.toB256 id :: Nat.toB256 survivor :: sg :: Nat.toB256 enable :: Nat.toB256 36 :: signer :: tag :: S) M G)
      (SFunc.callNext 119 t_063e_c5) (.done (.returned d))) :
    Manager s b (Nat.toB256 survivor) ∧ d.state = b.state ∧
      d.logs = b.logs ++ [configuredLog s id enable] := by
  have p := p0
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 119) (by decide) rfl p
  have log1 := cfgSilent (k := 119) (by decide) rfl e
  obtain ⟨mgr,a,m1,g1,f1,sa,rfl,r1,_,_,_⟩ := manager_check (n := 32+n) fork hv
    ⟨room.wf,room.free,room.low,by have := room.high; unfold managerSpace at this; omega⟩ e
  clear e
  obtain ⟨wf,fp,lo,hi⟩ := r1
  ow at p
  mnorm [fp] at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  mnorm [fp, sub_eq, Nat.add_sub_cancel] at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  refine ⟨mgr,sa,?_⟩
  show (a.addLog _).logs = _
  rw [Devm.addLog_logs]
  change a.logs = b.logs at log1
  have e2 : (if ¬enable = 0 then 1 else 0) = enable := by split <;> omega
  rw [log1]
  simp only [configuredLog, e2]

end Blanc.Lift.FlatSafeOwner.Config
