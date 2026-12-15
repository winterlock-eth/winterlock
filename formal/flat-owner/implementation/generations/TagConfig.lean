import FlatV.TagState

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row} {v : Scheme}

/-- Enabling writes the current era. Retiring a profile must not alias
the observed admission word, even if the profile itself is the target. -/
theorem tags (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b d c m e reads)
    (read : reads r v) (pre : Tags c (words s b) r v)
    (sep : cdw s 228 = 0 → Agile.ident v = targetId s →
      mapSlot (targetId s) 5 % 2^256 ≠ mapSlot (targetId s) 6 % 2^256) :
    Tags c (words s d) r v := by
  obtain ⟨auth,effect,_⟩ := configure image fresh fork sel run
  have frame := ctx.frames r v read
  have gen : era.read (words s d) = era.read (words s b) := by
    simp only [Field.read,era,effect.other 0 frame.era]
  have head : groupWords c (words s d) r.group 1 = groupWords c (words s b) r.group 1 := by
    simp only [groupWords,gen,ctx.hash,groups,atOffset]
    exact effect.other _ (frame.head 1 (by decide))
  have same : rowWords c (words s d) r 4 = rowWords c (words s b) r 4 := by
    simp only [rowWords,ctx.hash,rows,atOffset]
    exact effect.other _ (frame.row 4 (by decide))
  refine ⟨?_,?_,?_⟩
  · rw [gen]
    simpa only [rowEra,Field.read,same] using pre.row
  · rw [gen]
    simpa only [headEpoch,rowEra,rowEpoch,Field.read,same,head] using pre.epoch
  rw [gen]
  by_cases hit : Agile.ident v = targetId s
  · by_cases off : cdw s 228 = 0
    · have away : Untouched s (c.slot (Agile.ident v) 5) := by
        rw [Untouched,ite_eq_left off,ctx.hash,hit]
        exact sep off hit
      rw [effect.other _ away]
      exact pre.admission
    rw [Effect,ite_eq_right off] at effect
    have enabled := stored auth.adapter auth.dependency auth.oneTime effect.write (ctx.sep off)
    rw [ctx.hash,hit,enabled.admitted]
    simp only [era,Field.read,Nat.reduceMul,Nat.pow_zero,Nat.div_one,Nat.le_refl]
  rw [effect.other _ (frame.admission hit)]
  exact pre.admission

end Blanc.Lift.FlatSafeOwner.Config
