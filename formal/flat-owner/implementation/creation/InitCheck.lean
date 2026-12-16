import FlatV.InitFront
import FlatV.InitDecode
import FlatV.Layout

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (mword extHash hash_step)
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {impl : B256}

/-- `FLAT_SAFE_OWNER_RUNTIME`, the code hash the constructor requires of the implementation. -/
def runtimeHash : Nat := 0xb521fdbe7201a7e1dea455e3d255cec0d525a1d7a237cf6484cb1baa2e4f546c

/-- `Profiles.leanSphincsF()`, the descriptor the constructor builds in memory. -/
abbrev lsf : Flat.Storage.Profile := Flat.Storage.builtinProfile 1

/-- The descriptor at 0x180 and the free pointer after it. -/
structure First (M : Mem) : Prop where
  wf : Mem.Wf M
  free : mword M 64 = Nat.toB256 576
  adapter : mword M 384 = Nat.toB256 lsf.adapter
  runtime : mword M 416 = Nat.toB256 lsf.runtime
  dependency : mword M 448 = Nat.toB256 lsf.dependency
  dependencyRuntime : mword M 480 = Nat.toB256 lsf.dependencyRuntime
  parameters : mword M 512 = Nat.toB256 lsf.parameters
  oneTime : mword M 544 = Nat.toB256 0

private theorem masked (low : impl.toNat < 2^160) :
    (impl &&& Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]) = impl := by
  rw [← toB256_toNat impl]
  onorm

/-- The implementation's code hash must equal `FLAT_SAFE_OWNER_RUNTIME`. The
constructor then builds the leanSPHINCS-f descriptor and calls `_announce`. -/
theorem check (wf : Mem.Wf M) (free : mword M 64 = Nat.toB256 192) (low : impl.toNat < 2^160)
    (p : SFunc.RunCut prog s [] (St b [Nat.toB256 pk, impl] M G) t_002e_c0 (.done (.halted d))) :
    extHash b impl.toAdr = Nat.toB256 runtimeHash ∧
      ∃ c m gas u, c.state = b.state ∧ c.logs = b.logs ∧ First m ∧
        SFunc.Run prog s (St c [Nat.toB256 pk, Nat.toB256 384, Nat.toB256 0x14f, Nat.toB256 pk, impl] m gas)
          t_01b6_c19 (.returned u) ∧
        SFunc.RunCut prog s [] u t_014f_c12 (.done (.halted d)) := by
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  have logs := Ninst.logs_of_logSilent_any (by decide) step
  obtain ⟨a,_,same,rfl⟩ := hash_step step
  ow at p
  obr p with ok
  rw [masked low] at ok logs
  onorm at ok
  refine ⟨(eqCheck_ne_zero ok).symm,?_⟩
  unfold mword at free
  ow at p
  onorm at p
  simp only [read_snd,free] at p
  onorm at p
  mem_simp at p
  onorm at p
  simp only [List.set] at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,u,call,p⟩ := Member.call (k := 19) (by decide) rfl p
  refine ⟨a,_,_,u,same,logs,⟨by mem_disch,?_,?_,?_,?_,?_,?_,?_⟩,call,p⟩
  all_goals unfold mword; mem_simp; try rfl

end Blanc.Lift.Init.Member
