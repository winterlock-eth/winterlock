import FlatV.MigrationReturned

namespace Blanc.Lift.FlatSafeOwner.Live.Migration.MemberCall
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {x : MemberCall} {fuel : Nat}

/-- The decoder and STOP wrapper leave the helper's exit intact. A child
starts with empty output and no error, regardless of earlier calls. -/
theorem config_void (args : Entry x.inner x.start Config.selector fuel) : ReturnsVoid x := by
  intro d run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e0,o0,e1,o1,_,_,_,_,main⟩ :=
    Config.dispatchFull args.image args.fresh args.selector run
  have eq := helper_exit (k := 85) args.fork rfl main
  exact ⟨e1.trans (eq.1.symm.trans e0),o1.trans (eq.2.symm.trans o0)⟩

theorem edit_void (args : Entry x.inner x.start Edit.selector fuel) : ReturnsVoid x := by
  intro d run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e0,o0,e1,o1,_,_,_,_,main⟩ :=
    Edit.dispatchFull args.image args.fresh args.selector run
  have eq := helper_exit (k := 65) args.fork rfl main
  exact ⟨e1.trans (eq.1.symm.trans e0),o1.trans (eq.2.symm.trans o0)⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration.MemberCall
