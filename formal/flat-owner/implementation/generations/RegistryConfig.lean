import FlatV.RegistryState

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row} {v : Scheme}

namespace Config

/-- Enabling installs the complete profile whose hash selects the admission slot.
Retirement keeps the profile and admission intact, including for the target. -/
theorem registered (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b d c m e reads)
    (read : reads r v) (pre : Registered s b (Agile.ident v))
    (away : cdw s 228 = 0 ∨ Agile.ident v ≠ targetId s →
      ProfileApart (Agile.ident v) (Untouched s))
    (sep : cdw s 228 = 0 → Agile.ident v = targetId s →
      mapSlot (targetId s) 5 % 2^256 ≠ mapSlot (targetId s) 6 % 2^256) :
    Registered s d (Agile.ident v) := by
  obtain ⟨auth,effect,_⟩ := configure image fresh fork sel run
  by_cases hit : Agile.ident v = targetId s
  · by_cases off : cdw s 228 = 0
    · refine pre.keep (away (.inl off)) ?_ effect.other
      rw [Untouched,ite_eq_left off,hit]
      exact sep off hit
    rw [Effect,ite_eq_right off] at effect
    have enabled := stored auth.adapter auth.dependency auth.oneTime effect.write (ctx.sep off)
    rw [hit]
    intro _
    rw [enabled.profile]
    rfl
  refine pre.keep (away (.inr hit)) ?_ effect.other
  rw [← ctx.hash]
  exact (ctx.frames r v read).admission hit

end Config

namespace All

theorem retire_registered (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (ctx : RetireContext s b d c m e reads)
    (read : reads r v) (pre : Registered s b (Agile.ident v))
    (away : ProfileApart (Agile.ident v) (Apart (slotOf s b))) :
    Registered s d (Agile.ident v) := by
  obtain ⟨g,_,step,_⟩ := retire_step image fresh fork sel run ctx
  obtain ⟨k,actorLive,_⟩ := Agile.issuer_active step
  have a := ctx.layout k g actorLive r v read
  have call := (retire_checked image fresh fork sel run).1
  refine pre.keep away ?_ fun i h => call.writes.other i h.1 h.2
  rw [← a.hash]
  exact a.admission

end All
end Blanc.Lift.FlatSafeOwner
