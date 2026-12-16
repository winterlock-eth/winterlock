import FlatV.RegistryState

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row} {v : Scheme}

theorem Edit.registered (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector)
    (run : Exec 0 s b (.ok d)) (ctx : Edit.Context s b d c m e reads)
    (read : reads r v) (pre : Registered s b (Agile.ident v))
    (away : ProfileApart (Agile.ident v) (Edit.Untouched s b)) :
    Registered s d (Agile.ident v) := by
  have adm := (ctx.frames r v read).admission
  rw [ctx.hash] at adm
  exact pre.keep away adm (Edit.edit_head image fresh fork sel ctx.sep run).frame

end Blanc.Lift.FlatSafeOwner
