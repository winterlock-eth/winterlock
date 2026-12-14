import FlatV.BuildState

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift
set_option autoImplicit false

/-- Drop the gas equalities while retaining each step of the same execution. -/
theorem erase_exact {fs : List SFunc} {s : Sevm} {b : Devm} {f : SFunc} {o : Outcome}
    (run : SFunc.RunExact fs s b f o) : SFunc.Run fs s b f o := by
  induction run with
  | zero d h _ ih => exact .zero d (.of_popBurnBy h) ih
  | succ d w nz h _ ih => exact .succ d w nz (.of_popBurnBy h) ih
  | toZero d h _ ih => exact .toZero d (.of_popBurnBy h) ih
  | toSucc d w nz target h _ ih => exact .toSucc d w nz target (.of_popBurnBy h) ih
  | last h => exact .last h
  | next h _ ih => exact .next (Ninst.Run.of_runCompiled h) ih
  | dest h _ ih => exact .dest (Blanc.Devm.Burn.of_burnBy h) ih
  | jump d target h _ ih => exact .jump d target (.of_popBurnBy h) ih
  | ret d h => exact .ret d (.of_popBurnBy h)
  | callHalt d target h _ ih => exact .callHalt d target (.of_popBurnBy h) ih
  | callRet d target h _ _ a k => exact .callRet d target (.of_popBurnBy h) a k
  | pcAt h _ ih => exact .pcAt ⟨.none,True.intro,_,h⟩ h ih

end Blanc.Lift.Init.Member
