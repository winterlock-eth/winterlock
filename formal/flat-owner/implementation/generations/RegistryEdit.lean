import FlatV.RegistryState
import FlatV.EditBridge

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {v : Scheme}

/-- An edit writes no status word and no profile word it is separated from. -/
theorem Edit.registered (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector)
    (run : Exec 0 s b (.ok d)) (sep : Edit.Separated s b) (frame : Edit.Frame s b r v)
    (pre : Registered s b (Agile.ident v))
    (away : ProfileApart (Agile.ident v) (Edit.Untouched s b)) :
    Registered s d (Agile.ident v) :=
  pre.keep away frame.status (Edit.edit_head image fresh fork sel sep run).frame

end Blanc.Lift.FlatSafeOwner
