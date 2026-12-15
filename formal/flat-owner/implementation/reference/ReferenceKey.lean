import FlatV.AllMain
import FlatV.EditLsf
import FlatV.D6Model
import FlatV.SignReport

namespace Blanc.Lift.FlatSafeOwner.Reference
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {e : Agile.Env} {k : Credential} {digest : Nat}
  {statement : Agile.Statement}

/-- Fix the meaning of the model verifier on the actual statement and
the code at the matching profile. No assumption about a positive reply. -/
structure Reusable (s : Sevm) (b : Devm) (e : Agile.Env) (k : Credential)
    (digest : Nat) (statement : Agile.Statement) : Prop where
  pins : ∀ u : Devm, u.getStor = b.getStor →
    ProfileMatches u (evmProfile s b (Agile.ident (scheme k.key))) →
    LsfPins s u (evmProfile s b (Agile.ident (scheme k.key)))
  model : e.verify k.key statement =
    LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key)) (be 32 digest)

theorem Reusable.sound (h : Reusable s b e k digest statement)
    (fork : CoveredFork s.benvStat.fork) (reusable : Agile.kind (scheme k.key) = false) :
    Edit.SoundFor s b e k digest statement :=
  Edit.sound_lsf fork reusable h.pins h.model

end Blanc.Lift.FlatSafeOwner.Reference
