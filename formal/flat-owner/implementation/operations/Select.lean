import FlatV.Trail

namespace Blanc.Lift.FlatSafeOwner.Routes
open Jaune Blanc Blanc.Lift OwnerEvm Event
set_option autoImplicit false
set_option maxHeartbeats 6000000

def mutableSelectors : List Nat := [0x16f034f5, 0xf61a85ee, 0x195bdf67, 0x5fb551ea]

def plans (n : Nat) : List (List Event) :=
  if n = 0x16f034f5 then configure else
  if n = 0xf61a85ee then edit else
  if n = 0x195bdf67 then reset else
  if n = 0x5fb551ea then retire else
  if n = 0x1626ba7e ∨ n = 0x20c13b0b then [[verify]] else [[]]

private theorem selected {sevm : Sevm} {pre post : Devm} {M : Mem}
    {S : List B256} {G : Nat} {f : SFunc} (k n : Nat)
    (fork : CoveredFork sevm.benvStat.fork)
    (run : SFunc.RunCut prog sevm [] (St pre S M G) f (.done (.halted post)))
    (lookup : prog[k]? = some f) (plan : summary k = plans n)
    (sel : cdw sevm 0 / 2^224 = n) :
    ∃ x ∈ plans (cdw sevm 0 / 2^224), Trail sevm pre post x := by
  obtain ⟨x,h,t⟩ := trace fork (entry lookup).1 run.uncut
  rw [sel,← plan]
  exact ⟨x,(entry lookup).2 x h,t.before rfl⟩

local macro "dispatch " path:ident fork:ident k:num n:num : tactic =>
  `(tactic| (
    ow at $path
    obrto $path with matchSel
    swap
    · refine selected $k $n $fork $path rfl (by decide) ?_
      onorm at matchSel
      omega
    clear matchSel))

/-- The selector comes from the actual calldata, with no trusted mapping
from public methods to compiler entry numbers. -/
theorem operation_paths {sevm : Sevm} {pre post : Devm} (image : sevm.code = code)
    (fresh : Exec.FreshEntry sevm pre) (fork : CoveredFork sevm.benvStat.fork)
    (run : Exec 0 sevm pre (.ok post)) :
    ∃ x ∈ plans (cdw sevm 0 / 2^224), Trail sevm pre post x := by
  have hS : ShanghaiOnwards sevm.benvStat.fork := fork.shanghaiOnwards
  obtain ⟨f, hf, srun⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at srun
  have path := SFunc.Run.cut srun
  clear srun
  have hc0 := cdw_lt sevm 0
  ow at path
  obr path with hv
  ow at path
  obr path with length
  -- Three binary splits partition the table into seven triples and one group of four.
  iterate 3
    all_goals
      ow at path
      rcases ric_branch path with ⟨_, _, path⟩ | ⟨_, _, path⟩
  · dispatch path fork 213 0xe0651b00
    dispatch path fork 214 0xe26e4cf9
    dispatch path fork 215 0xee13aa7a
    dispatch path fork 216 0xf61a85ee
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 217 0x6b2817f5
    dispatch path fork 218 0x721672d8
    dispatch path fork 219 0xa7e5b751
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 220 0x5fb551ea
    dispatch path fork 221 0x68fa8822
    dispatch path fork 222 0x6976cb67
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 223 0x4fcf8636
    dispatch path fork 224 0x5a7c04d6
    dispatch path fork 225 0x5bf341c1
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 226 0x264ce8ef
    dispatch path fork 227 0x32235cdf
    dispatch path fork 228 0x49dd8510
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 229 0x22468e48
    dispatch path fork 230 0x250cc8d6
    dispatch path fork 231 0x264cbc18
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 232 0x16f034f5
    dispatch path fork 233 0x195bdf67
    dispatch path fork 234 0x20c13b0b
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 235 0x143e55e0
    dispatch path fork 236 0x14afb633
    dispatch path fork 237 0x1626ba7e
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim

theorem view_storage {sevm : Sevm} {pre post : Devm} (image : sevm.code = code)
    (fresh : Exec.FreshEntry sevm pre) (fork : CoveredFork sevm.benvStat.fork)
    (run : Exec 0 sevm pre (.ok post)) (view : cdw sevm 0 / 2^224 ∉ mutableSelectors) :
    post.getStor = pre.getStor := by
  obtain ⟨x,h,t⟩ := operation_paths image fresh fork run
  apply t.readOnly
  simp only [mutableSelectors,List.mem_cons,List.not_mem_nil,or_false,not_or] at view
  simp only [plans,ite_eq_right view.1,ite_eq_right view.2.1,ite_eq_right view.2.2.1,
    ite_eq_right view.2.2.2] at h
  split at h <;> simp only [List.mem_singleton] at h <;> subst x <;> simp

end Blanc.Lift.FlatSafeOwner.Routes
#print axioms Blanc.Lift.FlatSafeOwner.Routes.operation_paths
#print axioms Blanc.Lift.FlatSafeOwner.Routes.view_storage
