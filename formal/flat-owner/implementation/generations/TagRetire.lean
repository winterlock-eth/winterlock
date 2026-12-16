import FlatV.TagState
import FlatV.RetireModel
import FlatV.Retire
import FlatV.RowLaw

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {g : Local.Group} {r : Agile.Row} {v : Scheme}

/-- Retirement advances one head epoch and leaves both the stored row
tags and the admission era unchanged. The layout premises are the
retirement's per-lookup ones (`Lookup`). -/
theorem retire_tags (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (a : Lookup s b c m g r v)
    (pre : Tags c (words s b) r v) :
    Tags c (words s d) r v := by
  have call := (retire_checked image fresh fork sel run).1
  have gen := call.era_eq a.eraSlot
  have keep : ∀ i, Apart (slotOf s b) i → words s d i = words s b i :=
    fun i h => call.writes.other i h.1 h.2
  have tags : rowWords c (words s d) r 3 = rowWords c (words s b) r 3 := by
    simp only [rowWords,a.hash,rows,atOffset]
    exact keep _ (a.row 3 (by decide))
  have grows : headEpoch.read (groupWords c (words s b) r.group) ≤
      headEpoch.read (groupWords c (words s d) r.group) := by
    by_cases hit : r.group = cdw s 36
    · rw [hit,(call.head a.hash a.eraSlot).1]
      exact Nat.le_succ _
    have same : groupWords c (words s d) r.group 1 = groupWords c (words s b) r.group 1 := by
      have h := keep _ (a.rest hit 1 (by decide))
      simp only [headSlot] at h
      simp only [groupWords,gen,a.hash,groups,atOffset]
      exact h
    simp only [headEpoch,Field.read,same,Nat.le_refl]
  refine ⟨?_,?_,?_⟩
  · rw [gen]
    simpa only [rowEra,Field.read,tags] using pre.row
  · rw [gen]
    intro eq
    have same : rowEra.read (rowWords c (words s b) r) = eraOf (words s b) := by
      simpa only [rowEra,Field.read,tags] using eq
    apply Nat.le_trans _ grows
    simpa only [rowEpoch,Field.read,tags] using pre.epoch same
  rw [gen]
  have kept : statusAdmitted.read (statusWords c (words s d) (Agile.ident v)) =
      statusAdmitted.read (statusWords c (words s b) (Agile.ident v)) := by
    simp only [statusAdmitted, statusWords, Field.read, status, atSlot, Nat.add_zero, words_mod,
      keep _ a.status]
  rw [kept]
  exact pre.admission

end Blanc.Lift.FlatSafeOwner.All
