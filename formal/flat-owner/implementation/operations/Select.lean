import FlatV.Trail

namespace Blanc.Lift.FlatSafeOwner.Routes
open Jaune Blanc Blanc.Lift OwnerEvm Event
set_option autoImplicit false
set_option maxHeartbeats 6000000

def mutableSelectors : List Nat := [0x1407f688, 0x9d37f7b0, 0x8b66853c, 0xeb616328]

def plans (n : Nat) : List (List Event) :=
  if n = 0x1407f688 then configure else
  if n = 0x9d37f7b0 then edit else
  if n = 0x8b66853c then reset else
  if n = 0xeb616328 then retire else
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
  · dispatch path fork 159 0xa7e5b751
    dispatch path fork 160 0xe26e4cf9
    dispatch path fork 161 0xeb616328
    dispatch path fork 162 0xee11acdf
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 163 0x8c5fe32a
    dispatch path fork 164 0x9d37f7b0
    dispatch path fork 165 0xa47a97f7
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 166 0x6b2817f5
    dispatch path fork 167 0x721672d8
    dispatch path fork 168 0x8b66853c
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 169 0x632195b1
    dispatch path fork 170 0x68fa8822
    dispatch path fork 171 0x6976cb67
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 172 0x49dd8510
    dispatch path fork 173 0x5a7c04d6
    dispatch path fork 174 0x5bf341c1
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 175 0x250cc8d6
    dispatch path fork 176 0x264ce8ef
    dispatch path fork 177 0x32235cdf
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 178 0x1626ba7e
    dispatch path fork 179 0x20c13b0b
    dispatch path fork 180 0x22468e48
    exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · dispatch path fork 181 0x1407f688
    dispatch path fork 182 0x143e55e0
    dispatch path fork 183 0x14afb633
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
