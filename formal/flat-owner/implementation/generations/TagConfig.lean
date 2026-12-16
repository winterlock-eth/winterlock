import FlatV.TagState
import FlatV.ConfigFrame

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {r : Agile.Row} {v : Scheme}

/-- Enabling writes the current era. Retiring sets only the retirement byte of
the status word, which keeps the admission era. -/
theorem tags (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (frame : Frame s b c r v)
    (sep : cdw s 228 ≠ 0 → Separated (targetId s)) (pre : Tags c (words s b) r v) :
    Tags c (words s d) r v := by
  obtain ⟨auth,effect,_⟩ := configure image fresh fork sel run
  have z := effect.other 0 frame.era
  have gen : eraOf (words s d) = eraOf (words s b) := by
    unfold eraOf
    rw [show era.read (words s d) = era.read (words s b) by simp only [Field.read,era,z]]
  have head : groupWords c (words s d) r.group 1 = groupWords c (words s b) r.group 1 := by
    have h := effect.other _ (frame.head 1 (by decide))
    simp only [headSlot] at h
    simp only [groupWords,gen,hash,groups,atOffset]
    exact h
  have same : rowWords c (words s d) r 3 = rowWords c (words s b) r 3 := by
    simp only [rowWords,hash,rows,atOffset]
    exact effect.other _ (frame.row 3 (by decide))
  refine ⟨?_,?_,?_⟩
  · rw [gen]
    simpa only [rowEra,Field.read,same] using pre.row
  · rw [gen]
    simpa only [headEpoch,rowEra,rowEpoch,Field.read,same,head] using pre.epoch
  rw [gen]
  by_cases hit : Agile.ident v = targetId s
  · have before := pre.admission
    rw [hit, (status_reads (s := s) hash b _).2] at before
    rw [hit, (status_reads (s := s) hash d _).2]
    by_cases off : cdw s 228 = 0
    · rw [Effect,ite_eq_left off] at effect
      rw [effect,wrRetire,ite_eq_left rfl,(put_retired _).2]
      exact before
    rw [Effect,ite_eq_right off] at effect
    have enabled := stored auth.adapter auth.dependency effect.write (sep off)
    exact (enabled.admitted.trans (eraOf_words s b).symm).le
  have u := effect.other _ (frame.status hit)
  have kept : statusAdmitted.read (statusWords c (words s d) (Agile.ident v)) =
      statusAdmitted.read (statusWords c (words s b) (Agile.ident v)) := by
    simp only [statusAdmitted, statusWords, Field.read, status, atSlot, Nat.add_zero, words_mod, u]
  rw [kept]
  exact pre.admission

end Blanc.Lift.FlatSafeOwner.Config
