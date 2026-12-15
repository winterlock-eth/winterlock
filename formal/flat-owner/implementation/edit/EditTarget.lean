import FlatV.EditModel

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {g : Local.Group}

private theorem target_live (slot : c.slot = mapSlot) (chain : c.chain = chainOf s) :
    let data := rowData (words s d) (mapSlot (cdw s 36) 3)
    live c (words s d) (target s) =
      if data.era = words s d 0 % 2^64 ∧ data.epoch = rowHead (words s d) (cdw s 36)
      then some (installed s d, data.stamp) else none := by
  have key : atSlot (rowWords c (words s d) (target s)) rowKey.slot =
      row s d (mapSlot (cdw s 36) 3) := by
    funext i
    simp only [rowWords,slot,rowId_target,Storage.rows,rowKey,atSlot,Nat.zero_add,Nat.add_mod_mod,
      row,words,sto,toB256_mod]
  simp only [live,key,chain]
  simp only [rowEra,rowEpoch,era,headEpoch,rowStamp,Field.read,
    rowWords,groupWords,slot,rowId_target,Storage.rows,groups,atOffset,Nat.reduceMul,Nat.reducePow,
    Nat.div_one]
  have lt : words s d (mapSlot (cdw s 36) 3 + 3) < 2^256 := sto_lt ..
  simp only [Nat.reducePow] at lt
  rw [Nat.mod_eq_of_lt lt]
  rfl

theorem updated_target :
    Agile.row (updated s d m g) (target s) = (replacement s d).map
      (fun k => (k,Local.result (changeRequest s d m g).op)) := by
  simp only [Agile.row,updated,Local.commit,changeRequest,↓reduceIte,
    Local.result,Local.Group.put,Local.Group.get,Local.lookup]

/-- At the edited row, the new group prefix is the registration history.
A deletion clears the row's era, making it stale in a nonzero era. -/
theorem edit_target {stamp : Ledger → Agile.Row → Local.Group → Nat}
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (sep : Separated s b) (run : Exec 0 s b (.ok d))
    (slot : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (eraNZ : words s b 0 % 2^64 ≠ 0)
    (bind : keyWord s 68 0 ≠ 0 →
      stamp (updated s d m g).ledger (target s) (Local.result (changeRequest s d m g).op) =
        registration s (words s b) (words s b 1)) :
    live c (words s d) (target s) = (Agile.row (updated s d m g) (target s)).map
      (fun (k,h) => (k,stamp (updated s d m g).ledger (target s) h)) := by
  rw [target_live slot chain,updated_target]
  by_cases zero : keyWord s 68 0 = 0
  · have removed := (edit_delete image fresh fork sel zero run).1
    obtain ⟨_,_,clear⟩ := removed.change
    have same : words s d 0 = words s b 0 := (removed.head sep).era
    have cleared : rowData (words s d) (mapSlot (cdw s 36) 3) = blank := clear.blank
    simp only [cleared,same,blank,Ne.symm eraNZ, false_and,↓reduceIte,
      replacement,zero,Option.map_none]
  have result := (edit_live image fresh fork sel zero sep run).1
  have read : lookupData (words s d) (cdw s 36) = expectedRow s (words s b) := result.live
  unfold lookupData at read
  dsimp only at read
  split_ifs at read with generation epoch
  · simp only [generation.symm,epoch.symm,true_and,↓reduceIte]
    simp only [replacement,ite_eq_right zero,
      Option.map_some,bind zero,read,expectedRow]
  all_goals exact (result.stamp (congrArg RowData.stamp read.symm)).elim

end Blanc.Lift.FlatSafeOwner.Edit
