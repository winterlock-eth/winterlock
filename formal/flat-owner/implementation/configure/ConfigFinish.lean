import FlatV.ConfigArgs

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G id : Nat} {tag : B256} {S : List B256}

/-- The final manager lookup occurs after the profile update. The
subsequent event and return leave the observed storage unchanged. -/
theorem finish (fork : CoveredFork s.benvStat.fork) (sur : cdw s 292 < 2^128)
    (space : Space M 10000)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: (args s ++ tag :: S)) M G)
      t_0678_c3 (.done (.returned d))) :
    d.getStor = b.getStor ∧ Manager s d (Nat.toB256 (cdw s 292)) := by
  unfold args at p
  ow at p
  obtain ⟨after,Y,_,same,len,⟨_,check⟩,p⟩ := Edit.skip (k := 89) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  have manager := (manager_check (n := 0) sur (space.weaken (by decide)) fork check).1
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  have last := unchanged (k := 90) fork (by decide) rfl p.uncut
  exact ⟨last.trans same,manager.transport (last.trans same)⟩

end Blanc.Lift.FlatSafeOwner.Config
