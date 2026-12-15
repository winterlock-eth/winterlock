import FlatV.EditTarget
import FlatV.EditFrame

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {c : Codec} {e : Agile.Env}
  {m : Agile.State} {g : Local.Group} {reads : Agile.Row → Scheme → Prop}

/-- Establish canonical managers before invoking the model's step check.
Only the target can acquire a manager from the new credential. -/
theorem updated_canonical (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (run : Exec 0 s b (.ok d)) (old : ∀ r, Canonical m r) :
    ∀ r, Canonical (updated s d m g) r := by
  intro r k h found
  by_cases same : r = target s
  · rw [same,updated_target] at found
    by_cases zero : keyWord s 68 0 = 0
    · simp [replacement,zero] at found
    simp only [replacement,ite_eq_right zero,Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
    rw [← found.1]
    exact (edit_credential image fresh fork sel apart zero run).2.2.2
  rw [updated_other same] at found
  exact old r k h found

/-- The survivor can be the new manager itself. Its row and profile are
both interpreted from the storage inspected after all writes. -/
theorem edit_survivor_model (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot)
    (rep : Rep c reads (words s d) (updated s d m g))
    (cover : ∀ k h, Agile.row (updated s d m g) (survivor s) = some (k,h) →
      reads (survivor s) (scheme k.key))
    (some : ∃ v, reads (survivor s) v)
    (history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m)
    (env : ∀ i : Inspection s d (survivor s), ProfileEnvironment c e i) :
    Agile.manager e (updated s d m g) (survivor s) = true := by
  obtain ⟨_,_,_,_,_,_,init,finalStorage,hs,ht,hsur,start,body⟩ := dispatch image fresh sel run
  obtain ⟨_,manager,_⟩ := reach fork hs ht hsur init ⟨_,start _ (by decide)⟩ body
  obtain ⟨i⟩ := inspect (s := s) (b := d) (r := survivor s)
    (by rw [rowId_survivor]; exact manager.transport finalStorage)
  have law := read_law fork hash (by rw [rowId_survivor]; exact hsur)
    (by rw [rowId_survivor]; rfl) (profile_law fork hash (env i))
  obtain ⟨k,_,facts⟩ := manager_facts i law
  obtain ⟨v,read⟩ := some
  obtain ⟨h,row,_⟩ := live_registration (rep _ v read) facts.found
  have post := rep _ _ (cover k h row)
  have enabled := post.catalog.symm.trans facts.enabled
  obtain ⟨_,prior⟩ := history
  exact manager_of_row (updated_canonical image fresh fork sel apart run (canonical_reachable prior) _)
    row facts.right enabled (facts.present (post.kindOf enabled))

end Blanc.Lift.FlatSafeOwner.Edit
