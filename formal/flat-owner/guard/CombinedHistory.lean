import FlatV.Combined
import FlatV.PreviewHistory

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift FlatSafeOwner Hook

/-- History fixture with member-proxy signatures and member row lookups. -/
theorem combined_history {s : Sevm} {b : Devm} {w : Bundle.Session} {calls : Nat → Views.Call}
    (entry : Invocation s b w 256 .member)
    (safe : Views.Validated w b (bundle s) calls)
    (depth : 1 < s.depth)
    (installed : b.getCode FlatProxy.implementation.toAdr = FlatSafeOwner.code)
    (resources : Views.Resources s b) (history : Views.HistoryResources s b) :
    Outcome s b w calls :=
  compose hook_history le_rfl entry
    ⟨Views.memberAnswers entry.fork depth entry.pinned installed resources,
      fun _ => Views.memberHistoryAnswers entry.fork depth entry.pinned installed history⟩ safe

end Blanc.Lift.FlatTransactionGuard

#print axioms Blanc.Lift.FlatTransactionGuard.combined_history
