import FlatV.TagState

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {k : Credential} {g : Local.Group}
  {r : Agile.Row} {v : Scheme}

private theorem sibling_epoch (effect : HeadEffect s b d) (hash : c.slot = mapSlot)
    (sep : Frame s b c r v) :
    headEpoch.read (groupWords c (words s d) r.group) =
      headEpoch.read (groupWords c (words s b) r.group) := by
  simp only [groupWords,hash,effect.era_eq]
  simp only [groups,headEpoch,Field.read,atOffset,era,Nat.reduceMul,Nat.reducePow,Nat.div_one]
  by_cases same : r.group = (target s).group
  · rw [same]
    exact effect.epoch
  have keep : words s d _ = words s b _ := effect.frame _ (sep.rest same 1 (by decide))
  simp only [headSlot,era,Field.read,Nat.reduceMul,Nat.reducePow,Nat.div_one] at keep
  rw [keep]

private theorem target_tags (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (sep : Separated s b) :
    let a := rowWords c (words s d) (target s)
    rowEra.read a ≤ era.read (words s d) ∧
      rowEpoch.read a ≤ headEpoch.read (groupWords c (words s d) (target s).group) := by
  simp only [Field.read,rowEra,rowEpoch,era,headEpoch,rowWords,groupWords,hash,rowId_target,
    Storage.rows,groups,atOffset,Nat.reduceMul,Nat.reducePow,Nat.div_one]
  change (rowData (words s d) (mapSlot (cdw s 36) 3)).era ≤ words s d 0 % 2^64 ∧
    (rowData (words s d) (mapSlot (cdw s 36) 3)).epoch ≤ rowHead (words s d) (cdw s 36)
  by_cases zero : keyWord s 68 0 = 0
  · obtain ⟨_,_,clear⟩ := (edit_delete image fresh fork sel zero run).1.change
    have blanked : rowData (words s d) (mapSlot (cdw s 36) 3) = blank := clear.blank
    rw [blanked]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  have result := (edit_live image fresh fork sel zero sep run).1
  have read : lookupData (words s d) (cdw s 36) = expectedRow s (words s b) := result.live
  unfold lookupData at read
  dsimp only at read
  split_ifs at read with generation epoch
  · exact ⟨generation.ge,epoch.ge⟩
  all_goals exact (result.stamp (congrArg RowData.stamp read.symm)).elim

/-- Only the target receives a new tag. Deletion clears both fields, and
siblings keep their epoch bound even in the group whose head advanced. -/
theorem tags (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b d c m e reads)
    (_found : Agile.row m (actor s) = some (k,g)) (read : reads r v)
    (pre : Tags c (words s b) r v) :
    Tags (nextCodec s c m k g (replacement s d)) (words s d) r v := by
  suffices post : Tags c (words s d) r v from ⟨post.row,post.epoch,post.admission⟩
  have effect := edit_head image fresh fork sel ctx.sep run
  have sep := ctx.frames r v read
  have admission : words s d (c.slot (Agile.ident v) 5) = words s b (c.slot (Agile.ident v) 5) :=
    effect.frame _ sep.admission
  refine ⟨?_,?_,by rw [admission,effect.era_eq]; exact pre.admission⟩
  all_goals
    by_cases same : r = target s
    · subst r
      have tag := target_tags image fresh fork sel run ctx.hash ctx.sep
      first | exact tag.1 | exact fun _ => tag.2
    have keep : rowWords c (words s d) r 4 = rowWords c (words s b) r 4 := by
      simp only [rowWords,ctx.hash,atOffset]
      exact effect.frame _ (sep.row same 4 (by decide))
    rw [effect.era_eq]
    try rw [sibling_epoch effect ctx.hash sep]
    simp only [rowEra,rowEpoch,Field.read,keep]
    first | exact pre.row | exact pre.epoch

end Blanc.Lift.FlatSafeOwner.Edit
