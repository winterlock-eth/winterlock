import FlatV.Dispatch
import FlatV.Select
import FlatV.ConfigFront
import FlatV.ResetFront
import FlatV.RetireFront
import FlatV.EditFront

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

/-- A dispatched selector outside the four state transitions and both
signature queries. In particular this case excludes an unknown fallback. -/
def Other (s : Sevm) : Prop :=
  let n := cdw s 0 / 2^224
  n ∈ selectors ∧ n ≠ Config.selector ∧ n ≠ Edit.selector ∧ n ≠ Reset.selector ∧
    n ≠ retireSelector ∧ n ≠ 0x1626ba7e ∧ n ≠ 0x20c13b0b

theorem cases_of_run {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (run : Exec 0 s b (.ok d)) :
    cdw s 0 / 2^224 = Config.selector ∨ cdw s 0 / 2^224 = Edit.selector ∨
    cdw s 0 / 2^224 = Reset.selector ∨ cdw s 0 / 2^224 = retireSelector ∨
    cdw s 0 / 2^224 = 0x1626ba7e ∨ cdw s 0 / 2^224 = 0x20c13b0b ∨
    (Other s ∧ d.getStor = b.getStor) := by
  iterate 6 apply or_iff_not_imp_left.mpr; intro
  rename_i cfg edit reset retire standard legacy
  refine ⟨⟨selector_cases image fresh fork run,cfg,edit,reset,retire,standard,legacy⟩,
    Routes.view_storage image fresh fork run ?_⟩
  simp only [Routes.mutableSelectors,List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨cfg,edit,reset,retire⟩

end Blanc.Lift.FlatSafeOwner.All
