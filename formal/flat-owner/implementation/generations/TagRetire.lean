import FlatV.TagState

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row} {v : Scheme}

/-- Retirement advances one head epoch and leaves both the stored row
tags and the admission era unchanged. -/
theorem retire_tags (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (ctx : RetireContext s b d c m e reads)
    (read : reads r v) (pre : Tags c (words s b) r v) :
    Tags c (words s d) r v := by
  obtain ⟨g,_,step,_⟩ := retire_step image fresh fork sel run ctx
  obtain ⟨k,actorLive,_⟩ := Agile.issuer_active step
  have a := ctx.layout k g actorLive r v read
  have call := (retire_checked image fresh fork sel run).1
  have gen := call.era_eq a.eraSlot
  have keep : ∀ i, Apart (slotOf s b) i → words s d i = words s b i :=
    fun i h => call.writes.other i h.1 h.2
  have tags : rowWords c (words s d) r 4 = rowWords c (words s b) r 4 := by
    simp only [rowWords,a.hash,rows,atOffset]
    exact keep _ (a.row 4 (by decide))
  have grows : headEpoch.read (groupWords c (words s b) r.group) ≤
      headEpoch.read (groupWords c (words s d) r.group) := by
    by_cases hit : r.group = cdw s 36
    · rw [hit,(call.head a.hash a.eraSlot).1]
      exact Nat.le_succ _
    have same : groupWords c (words s d) r.group 1 = groupWords c (words s b) r.group 1 := by
      simp only [groupWords,gen,a.hash,groups,atOffset]
      exact keep _ (a.rest hit 1 (by decide))
    simp only [headEpoch,Field.read,same,Nat.le_refl]
  refine ⟨?_,?_,?_⟩
  · rw [gen]
    simpa only [rowEra,Field.read,tags] using pre.row
  · rw [gen]
    intro eq
    have same : rowEra.read (rowWords c (words s b) r) = era.read (words s b) := by
      simpa only [rowEra,Field.read,tags] using eq
    apply Nat.le_trans _ grows
    simpa only [rowEpoch,Field.read,tags] using pre.epoch same
  rw [gen,keep _ a.admission]
  exact pre.admission

end Blanc.Lift.FlatSafeOwner.All
