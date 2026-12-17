import FlatV.TagState
import FlatV.ConfigSwitch
import FlatV.ResetBridge

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}

/-- Old rows remain strictly older than the new era, so their epoch is
irrelevant. The one live heir has exactly the new head's epoch. -/
theorem tags_of_effect (hash : c.slot = mapSlot) (auth : Authorized s b)
    (post : Effect s b d) (keep : r ≠ heir s → Untouched s (mapSlot (rowId r) 3 + 3))
    (away : Agile.ident v ≠ cdw s 100 → Untouched s (mapSlot (Agile.ident v) 5))
    (pre : Tags c (words s b) r v) : Tags (nextCodec s b c) (words s d) r v := by
  obtain ⟨_, gen, advance⟩ := era_after auth post
  suffices h : Tags c (words s d) r v from h.transport rfl
  have admission : statusAdmitted.read (statusWords c (words s d) (Agile.ident v)) ≤ eraOf (words s d) := by
    rw [(Config.status_reads (s := s) hash d _).2, gen]
    by_cases same : Agile.ident v = cdw s 100
    · rw [same, post.admitted]
    · rw [post.other _ (away same), ← (Config.status_reads (s := s) hash b _).2]
      exact pre.admission.trans advance.le
  by_cases hr : r = heir s
  · subst r
    have two : cdw s 36 ≠ 1 := by
      have pos := eraWord_pos (sto b s.currentTarget)
      have adv := advance
      rw [eraOf_words] at adv
      omega
    have gr : ¬ genesisRow (words s d) (heir s) := fun h => two (gen ▸ h.2.2.1)
    have live := heir_live hash auth post
    rw [live_stored c (words s d) (heir s) gr] at live
    split at live
    · rename_i h
      exact ⟨h.1.le, fun _ => h.2.le, admission⟩
    · cases live
  have same : rowWords c (words s d) r 3 = rowWords c (words s b) r 3 := by
    simp only [rowWords,hash,rows,atOffset]
    exact post.other _ (keep hr)
  have old : rowEra.read (rowWords c (words s d) r) = rowEra.read (rowWords c (words s b) r) := by
    simp only [rowEra,Field.read,same]
  have lt : rowEra.read (rowWords c (words s d) r) < eraOf (words s d) := by
    rw [old, gen]
    exact lt_of_le_of_lt pre.row advance
  exact ⟨lt.le, fun h => absurd h lt.ne, admission⟩

theorem tags {u : Devm} {m : Agile.State} {e : Deadline.Env} {reads : Agile.Row → Scheme → Prop}
    (image : s.code = code) (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d))
    (ctx : Context s b u c m e reads) (read : reads r v) (pre : Tags c (words s b) r v) :
    Tags (nextCodec s b c) (words s d) r v := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  have frame := ctx.frames r v read
  exact tags_of_effect ctx.hash auth (effect auth applied ctx.sep ctx.blank) frame.row frame.admission pre

end Blanc.Lift.FlatSafeOwner.Reset
