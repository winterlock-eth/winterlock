import FlatV.ViewThreshold
import FlatV.ViewHead
import FlatV.ViewActivity
import FlatV.ViewProfile
import FlatV.ViewGrant
import FlatV.ViewConfigureDigest
import FlatV.ViewRetireDigest
import FlatV.ViewApprovalDigest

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
#print axioms Blanc.Lift.FlatSafeOwner.Views.returnDigest
#print axioms Blanc.Lift.FlatSafeOwner.Views.digestBody
#print axioms Blanc.Lift.FlatSafeOwner.Views.retireArgs
#print axioms Blanc.Lift.FlatSafeOwner.Views.configureArgs
#print axioms Blanc.Lift.FlatSafeOwner.Views.resetArgs
#print axioms Blanc.Lift.FlatSafeOwner.Views.editArgs
#print axioms Blanc.Lift.FlatSafeOwner.Views.approvalArgs
#print axioms Blanc.Lift.FlatSafeOwner.Views.editDigest
#print axioms Blanc.Lift.FlatSafeOwner.Views.resetDigest
#print axioms Blanc.Lift.FlatSafeOwner.Views.configureDigest
#print axioms Blanc.Lift.FlatSafeOwner.Views.retireDigest
#print axioms Blanc.Lift.FlatSafeOwner.Views.approvalDigest

#print axioms Blanc.Lift.FlatSafeOwner.Views.rowOutput
#print axioms Blanc.Lift.FlatSafeOwner.Views.guardReply
#print axioms Blanc.Lift.FlatSafeOwner.Views.stable
#print axioms Blanc.Lift.FlatSafeOwner.Views.memberAnswers
#print axioms Blanc.Lift.FlatSafeOwner.Views.directAnswers
#print axioms Blanc.Lift.FlatSafeOwner.Views.implementationCall
#print axioms Blanc.Lift.FlatSafeOwner.Views.observed
#print axioms Blanc.Lift.FlatSafeOwner.Views.accepted
#print axioms Blanc.Lift.FlatSafeOwner.Views.countedCalls
#print axioms Blanc.Lift.FlatSafeOwner.Views.historyRoot
#print axioms Blanc.Lift.FlatSafeOwner.Views.historyRoot_succeeds
#print axioms Blanc.Lift.FlatSafeOwner.Views.guardHistoryReply
#print axioms Blanc.Lift.FlatSafeOwner.Views.memberHistoryAnswers
#print axioms Blanc.Lift.FlatSafeOwner.Views.directHistoryAnswers

open Blanc.Lift.FlatSafeOwner.Views in
#eval [rowSelector, planSelector, eraSelector, retiredSelector, headSelector, activeSelector, profileSelector,
  editDigestSelector, resetDigestSelector, configureDigestSelector, retireDigestSelector, approvalDigestSelector,
  historySelector] ++
  [Right.manage, .rotate, .issue, .transaction, .message, .recover].map Right.selector
