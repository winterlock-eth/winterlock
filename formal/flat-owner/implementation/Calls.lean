import FlatV.Cert
import Blanc.Lift.CallRestriction
import Blanc.Lift.StaticcallCapability

/-! Properties of the generated program, independent of the lift certificate proof. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift

abbrev prog : List SFunc := Cert.prog cert

theorem cert_execs_staticcall :
    ∀ f ∈ prog, f.execsSatisfy Xinst.isStaticcall = true :=
  List.all_eq_true.mp (show prog.all (fun f => f.execsSatisfy Xinst.isStaticcall) = true by
    decide +kernel)

end Blanc.Lift.FlatSafeOwner
