import FlatV.TagState

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}

/-- Old rows remain strictly older than the new era, so their epoch is
irrelevant. The one live heir has exactly the new head's epoch. -/
theorem tags_of_effect (hash : c.slot = mapSlot) (auth : Authorized s b)
    (post : Effect s b d) (keep : r ≠ heir s → Untouched s (mapSlot (rowId r) 3 + 4))
    (away : Agile.ident v ≠ cdw s 100 → Untouched s (c.slot (Agile.ident v) 5))
    (pre : Tags c (words s b) r v) : Tags (nextCodec s b c) (words s d) r v := by
  have generation : era.read (words s d) = cdw s 36 := by
    change words s d 0 / 1 % 2^64 = _
    rw [Nat.div_one,post.era]
  have advance : era.read (words s b) < era.read (words s d) := by
    rw [generation]
    change words s b 0 / 1 % 2^64 < _
    rw [Nat.div_one]
    exact auth.advance
  have admission : words s d (c.slot (Agile.ident v) 5) % 2^64 ≤ era.read (words s d) := by
    by_cases same : Agile.ident v = cdw s 100
    · rw [same,hash,post.admitted,generation]
    rw [post.other _ (away same)]
    exact pre.admission.trans advance.le
  by_cases same : r = heir s
  · subst r
    have live := heir_live hash post
    simp only [Storage.live] at live
    split at live
    · rename_i h
      exact ⟨h.1.le,fun _ => h.2.le,admission⟩
    contradiction
  have old : rowEra.read (rowWords c (words s d) r) = rowEra.read (rowWords c (words s b) r) := by
    simp only [rowEra,Field.read,rowWords,hash,Storage.rows,atOffset,post.other _ (keep same)]
  have lt := lt_of_le_of_lt (old.le.trans pre.row) advance
  exact ⟨lt.le,fun h => (lt.ne h).elim,admission⟩

theorem tags {m : Agile.State} {e : Agile.Env} {reads : Agile.Row → Scheme → Prop}
    (image : s.code = code) (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d))
    (ctx : Context s b c m e reads) (read : reads r v) (pre : Tags c (words s b) r v) :
    Tags (nextCodec s b c) (words s d) r v := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  have frame := ctx.frames r v read
  exact tags_of_effect ctx.hash auth (effect auth applied ctx.sep ctx.blank) frame.row frame.admission pre

end Blanc.Lift.FlatSafeOwner.Reset
