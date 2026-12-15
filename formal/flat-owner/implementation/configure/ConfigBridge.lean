import FlatV.ConfigFrame
import FlatV.ConfigStep

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure Context (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) extends Checks s b d c m e reads where
  sep : cdw s 228 ≠ 0 → Separated (targetId s)
  frames : ∀ r v, reads r v → Frame s b c r v

/-- The selected profile changes phase. The code check for enabling
uses the descriptor supplied to this call. Retiring also works for
a previously fresh scheme and never needs that scheme's code. -/
theorem configure_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b d c m e reads) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Agile.kind (scheme k.key) = false ∧
      modelDigest s c m g = configHash s (words s b) (targetId s) ∧
      Agile.step e (domain s) m (action s m g) (survivor s) = some (next s m) ∧
      Rep c reads (words s d) (next s m) ∧ Agile.manager e (next s m) (survivor s) = true := by
  obtain ⟨auth,effect,sur⟩ := configure image fresh fork sel run
  have post : Rep c reads (words s d) (next s m) := fun r v read =>
    preserve ctx.hash auth effect ctx.sep (ctx.frames r v read) (ctx.pre r v read)
  obtain ⟨k,g,found,reuse,digest,result,manager⟩ := step fork auth effect sur ctx.toChecks post
  exact ⟨k,g,found,reuse,digest,result,post,manager⟩

end Blanc.Lift.FlatSafeOwner.Config
