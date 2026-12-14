import FlatV.ResetGrant
import FlatV.ResetEffect
import FlatV.ResetRepresentation

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure Context (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) extends Checks s b c m e reads where
  sep : Separated s
  blank : ∀ i, i < 2 → words s b (rootHead s+i) = 0
  frames : ∀ r v, reads r v → Frame s b c r v

/-- Two signatures on the same plan under distinct roles suffice to move
to the new book. The observations include all rows requested by reads. -/
theorem reset_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b c m e reads) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Signer s b c m k g ∧
      Agile.step e (domain s) m (action s m) (heir s) = some (next s m) ∧
      Rep (nextCodec s b c) reads (words s d) (next s m) ∧ Agile.manager e (next s m) (heir s) = true := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  obtain ⟨k,g,found,sign,result,manager⟩ := grant fork auth ctx.toChecks
  have post := effect auth applied ctx.sep ctx.blank
  refine ⟨k,g,found,sign,result,?_,manager⟩
  intro r v read
  exact preserve_reset ctx.hash ctx.head auth post (ctx.pre r v read) (ctx.frames r v read)

end Blanc.Lift.FlatSafeOwner.Reset
