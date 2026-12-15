import FlatV.ConfigArgs
import FlatV.EditLogFrame

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G id : Nat} {tag : B256} {S : List B256}

def configuredLog (s : Sevm) (id : Nat) : Log :=
  ⟨s.currentTarget,[Nat.toB256 0xb7721e1c0852071bdcdd95e30196992e6e6e52625ec32e4b8c43ef956f5135a7,
    Nat.toB256 id],(Nat.toB256 (if ¬cdw s 228 = 0 then 1 else 0)).toBytes⟩

/-- The final manager lookup occurs after the profile update. The
subsequent event and return leave the observed storage unchanged. -/
theorem finish (fork : CoveredFork s.benvStat.fork) (sur : cdw s 292 < 2^128)
    (space : Space M 10000)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: (args s ++ tag :: S)) M G)
      t_0678_c3 (.done (.returned d))) :
    d.getStor = b.getStor ∧ Manager s d (Nat.toB256 (cdw s 292)) ∧
      d.logs = b.logs ++ [configuredLog s id] := by
  unfold args at p
  ow at p
  obtain ⟨after,Y,_,same,len,⟨_,check⟩,p⟩ := Edit.skip (k := 89) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  obtain ⟨manager,f,wf,fp,lo,hi⟩ := manager_check (n := 32) sur (space.weaken (by decide)) fork check
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  have last := unchanged (k := 90) fork (by decide) rfl p.uncut
  refine ⟨last.trans same,manager.transport (last.trans same),?_⟩
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have stable := silentCall (k := 89) (by decide) rfl check
  have word {m : Mem} {x : B256} (wf : Mem.Wf m) :
      ((m.write f x.toBytes).read f 32).1 = x.toBytes :=
    read_write_self wf (B256.length_toBytes _).symm
  onorm
  simp only [fp]
  onorm
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp]
  have len : (Nat.toB256 (32+f)-Nat.toB256 f).toNat = 32 := by rw [sub_eq,toNat_toB256']; omega
  have ptr : (Nat.toB256 f).toNat = f := by rw [toNat_toB256']; omega
  rw [ptr,len,word (wf.extend 64 32),← stable]
  rfl

end Blanc.Lift.FlatSafeOwner.Config
