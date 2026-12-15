import FlatV.Combined
import FlatV.PreviewCurrent

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift FlatSafeOwner Hook

/-- Current-only fixture with direct owner signatures and row lookups. -/
theorem combined_current {s : Sevm} {b : Devm} {w : Bundle.Session} {calls : Nat → Views.Call}
    (entry : Invocation s b w 0 .direct)
    (safe : Views.Validated w b (bundle s) calls) :
    Outcome s b w calls :=
  compose hook_current (by decide) entry ⟨Views.directAnswers entry.fork entry.pinned,fun nz => (nz rfl).elim⟩ safe

end Blanc.Lift.FlatTransactionGuard

#print axioms Blanc.Lift.FlatTransactionGuard.combined_current
