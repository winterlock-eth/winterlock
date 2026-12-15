import FlatV.ViewHead
import FlatV.ViewActivity
import FlatV.ViewProfile

#print axioms Blanc.Lift.FlatSafeOwner.Views.widths
#print axioms Blanc.Lift.FlatSafeOwner.Views.encode
#print axioms Blanc.Lift.FlatSafeOwner.Views.id_decode
#print axioms Blanc.Lift.FlatSafeOwner.Views.rowAt
#print axioms Blanc.Lift.FlatSafeOwner.Views.decodeExact
#print axioms Blanc.Lift.FlatSafeOwner.Views.encodeExact
#print axioms Blanc.Lift.FlatSafeOwner.Views.rowAt_succeeds
#print axioms Blanc.Lift.FlatSafeOwner.Views.finishWord
#print axioms Blanc.Lift.FlatSafeOwner.Views.flag
#print axioms Blanc.Lift.FlatSafeOwner.Views.planHash
#print axioms Blanc.Lift.FlatSafeOwner.Views.era
#print axioms Blanc.Lift.FlatSafeOwner.Views.readView
#print axioms Blanc.Lift.FlatSafeOwner.Views.decodeWord
#print axioms Blanc.Lift.FlatSafeOwner.Views.returnBool
#print axioms Blanc.Lift.FlatSafeOwner.Views.retired
#print axioms Blanc.Lift.FlatSafeOwner.Views.decodeGroup
#print axioms Blanc.Lift.FlatSafeOwner.Views.encodeHead
#print axioms Blanc.Lift.FlatSafeOwner.Views.head
#print axioms Blanc.Lift.FlatSafeOwner.Views.presenceMiss
#print axioms Blanc.Lift.FlatSafeOwner.Views.active
#print axioms Blanc.Lift.FlatSafeOwner.Views.encodeProfile
#print axioms Blanc.Lift.FlatSafeOwner.Views.profileOf

open Blanc.Lift.FlatSafeOwner.Views in
#eval [rowSelector, planSelector, eraSelector, retiredSelector, headSelector, activeSelector, profileSelector] ++
  [Right.manage, .rotate, .issue, .transaction, .message, .recover].map Right.selector
