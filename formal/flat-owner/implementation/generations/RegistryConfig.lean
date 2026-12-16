import FlatV.RegistryState
import FlatV.ConfigFrame

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {g : Local.Group}
  {r : Agile.Row} {v : Scheme}

namespace Config

/-- Enabling installs the complete profile whose hash selects the status word
(none for a built-in ID, whose profile comes from code). Retirement keeps the
profile and the admission era intact, including for the target. -/
theorem registered (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (frame : Frame s b c r v)
    (sep : cdw s 228 ≠ 0 → Separated (targetId s)) (pre : Registered s b (Agile.ident v))
    (away : cdw s 228 = 0 ∨ Agile.ident v ≠ targetId s →
      ProfileApart (Agile.ident v) (Untouched s)) :
    Registered s d (Agile.ident v) := by
  obtain ⟨auth,effect,_⟩ := configure image fresh fork sel run
  by_cases hit : Agile.ident v = targetId s
  · by_cases off : cdw s 228 = 0
    · have profile := profile_eq (away (.inl off)) effect.other
      have w := effect
      rw [Effect,ite_eq_left off] at w
      have adm : words s d (mapSlot (Agile.ident v) 5) % 2^64 =
          words s b (mapSlot (Agile.ident v) 5) % 2^64 := by
        unfold words
        rw [w,wrRetire,hit,ite_eq_left rfl]
        exact (put_retired _).2
      unfold Registered
      rw [adm,profile]
      exact pre
    rw [Effect,ite_eq_right off] at effect
    have enabled := stored auth.adapter auth.dependency effect.write (sep off)
    rw [hit]
    intro _
    unfold words
    rw [enabled.profile]
    split
    · rfl
    · exact builtin_hash _ (by assumption)
  refine pre.keep (away (.inr hit)) ?_ effect.other
  rw [← hash]
  exact frame.status hit

end Config

namespace All

/-- Group retirement writes one head word; profiles and status words it misses
keep their registration. The layout premises are the retirement's per-lookup ones. -/
theorem retire_registered (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (a : Lookup s b c m g r v) (pre : Registered s b (Agile.ident v))
    (away : ProfileApart (Agile.ident v) (Apart (slotOf s b))) :
    Registered s d (Agile.ident v) := by
  have call := (retire_checked image fresh fork sel run).1
  refine pre.keep away ?_ fun i h => call.writes.other i h.1 h.2
  rw [← a.hash]
  exact a.status

end All
end Blanc.Lift.FlatSafeOwner
