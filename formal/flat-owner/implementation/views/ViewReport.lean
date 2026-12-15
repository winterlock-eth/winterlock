import FlatV.ViewGuard
import FlatV.ViewQuery
import FlatV.ViewPlan

#print axioms Blanc.Lift.FlatSafeOwner.Views.widths
#print axioms Blanc.Lift.FlatSafeOwner.Views.encode
#print axioms Blanc.Lift.FlatSafeOwner.Views.id_decode
#print axioms Blanc.Lift.FlatSafeOwner.Views.rowAt
#print axioms Blanc.Lift.FlatSafeOwner.Views.finishWord
#print axioms Blanc.Lift.FlatSafeOwner.Views.flag
#print axioms Blanc.Lift.FlatSafeOwner.Views.planHash
#print axioms Blanc.Lift.FlatSafeOwner.Views.era

#print axioms Blanc.Lift.FlatSafeOwner.Views.rowOutput
#print axioms Blanc.Lift.FlatSafeOwner.Views.guardReply

open Blanc.Lift.FlatSafeOwner.Views in
#eval [rowSelector, planSelector, eraSelector] ++
  [Right.manage, .rotate, .issue, .transaction, .message, .recover].map Right.selector
