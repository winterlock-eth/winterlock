import FlatV.Lift
import OwnerEvm.Walk
import OwnerEvm.Norm

/-! No successful fallback. The list is checked against the freshly compiled
ABI. Only configure, edit, retireGroup and reset are declared non-view. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm

def selectors : List Nat := [
  0x143e55e0, 0x14afb633, 0x1626ba7e, 0x16f034f5, 0x195bdf67, 0x20c13b0b,
  0x22468e48, 0x250cc8d6, 0x264cbc18, 0x264ce8ef, 0x32235cdf, 0x49dd8510,
  0x4fcf8636, 0x5a7c04d6, 0x5bf341c1, 0x5fb551ea, 0x68fa8822, 0x6976cb67, 0x6b2817f5,
  0x721672d8, 0xa7e5b751, 0xe0651b00, 0xe26e4cf9, 0xee13aa7a, 0xf61a85ee
]

theorem selector_cases {sevm : Sevm} {pre post : Devm} (image : sevm.code = code)
    (fresh : Exec.FreshEntry sevm pre) (fork : CoveredFork sevm.benvStat.fork)
    (run : Exec 0 sevm pre (.ok post)) : cdw sevm 0 / 2^224 ∈ selectors := by
  have hS : ShanghaiOnwards sevm.benvStat.fork := fork.shanghaiOnwards
  by_contra hno
  obtain ⟨f, hf, srun⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at srun
  have path := SFunc.Run.cut srun
  clear srun
  have hc0 := cdw_lt sevm 0
  simp only [selectors, List.mem_cons, List.not_mem_nil, or_false, not_or, Nat.reducePow] at hno hc0
  ow at path
  obr path with hv
  ow at path
  obr path with length
  -- Three binary splits partition the table into seven triples and one group of four.
  iterate 3
    all_goals
      ow at path
      rcases ric_branch path with ⟨_, _, path⟩ | ⟨_, _, path⟩
  iterate 3
    all_goals
      ow at path
      obrto path with matchSel
      swap
      · onorm at matchSel
        omega
      clear matchSel
  · ow at path
    obrto path with matchSel
    · exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
    onorm at matchSel
    omega
  all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim

end Blanc.Lift.FlatSafeOwner

#print axioms Blanc.Lift.FlatSafeOwner.selector_cases
#eval Blanc.Lift.FlatSafeOwner.selectors
