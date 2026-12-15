import FlatV.ResetEffectDefs

/-! Reset starts a fresh book. Only the heir carries the new generation.
Other rows may retain their old bytes, as may permanent tombstones. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme} {m : Agile.State}

/-- The new ledger has one registration. Its stamp commits to both roles
and the prior issuer. The plan codec uses the four ABI words. -/
def nextCodec (s : Sevm) (b : Devm) (c : Codec) : Codec :=
  { c with
    plan := fun p => Hk (be 32 p.height ++ be 32 (rowId ⟨p.group,p.id⟩) ++
      be 32 p.verifier ++ be 32 p.pk)
    stamp := fun _ _ _ => newStamp s b }

theorem nextCodec_plan (s : Sevm) (b : Devm) (c : Codec) :
    (nextCodec s b c).plan (plan s) = planHash s := by
  simp only [nextCodec,plan,planHash]
  rw [show rowId ⟨(heir s).group,(heir s).id⟩ = cdw s 68 from rowId_heir s]

/-- Queries only need separation for the reads they actually use.
Unrelated rows require their era tag alone. -/
structure Frame (s : Sevm) (b : Devm) (c : Codec) (r : Agile.Row) (v : Scheme) : Prop where
  named : Agile.ident v = cdw s 100 → v = .reusable (cdw s 100)
  row : r ≠ heir s → Untouched s (mapSlot (rowId r) 3 + 4)
  old : r ≠ heir s → rowEra.read (rowWords c (words s b) r) ≤ era.read (words s b)
  rest : r.group ≠ (heir s).group → ∀ i, i < 2 →
    Untouched s (headSlot (cdw s 36) r.group + i)
  blank : r.group ≠ (heir s).group → ∀ i, i < 2 →
    words s b (headSlot (cdw s 36) r.group + i) = 0
  admission : Agile.ident v ≠ cdw s 100 → Untouched s (c.slot (Agile.ident v) 5)
  bounded : words s b (c.slot (Agile.ident v) 5) % 2^64 ≤ era.read (words s b)
  tombstone : Untouched s (c.slot (Agile.ident v) 6)
  profileFlag : Agile.ident v = cdw s 100 → Untouched s (mapSlot (cdw s 100) 4 + 5)

theorem next_book (s : Sevm) (m : Agile.State) (group : Nat) :
    (next s m).ledger.current.base.book group =
      if group = (heir s).group then newGroup s else ⟨0,[]⟩ := rfl

theorem next_row (s : Sevm) (m : Agile.State) (r : Agile.Row) :
    Agile.row (next s m) r = if r = heir s then some (managerKey s,newGroup s) else none := by
  rw [Agile.row,next_book]
  by_cases same : r = heir s
  · subst r
    simp only [↓reduceIte,newGroup,Local.Group.get,Local.lookup,Option.map_some]
  by_cases group : r.group = (heir s).group
  · have ne : r.id ≠ (heir s).id := fun h => same (congrArg₂ Agile.Row.mk group h)
    simp only [group,↓reduceIte,newGroup,Local.Group.get,Local.lookup,
      ite_eq_right ne,ite_eq_right same]
  simp only [ite_eq_right group,ite_eq_right same,Local.Group.get,Local.lookup]

private theorem generation (effect : Effect s b d) : era.read (words s d) = cdw s 36 := by
  change words s d 0 / 1 % 2^64 = _
  rw [Nat.div_one,effect.era]

private theorem advances (auth : Authorized s b) (effect : Effect s b d) :
    era.read (words s b) < era.read (words s d) := by
  rw [generation effect]
  change words s b 0 / 1 % 2^64 < _
  rw [Nat.div_one]
  exact auth.advance

private theorem group_fields (hash : c.slot = mapSlot) (head : c.head = Edit.historyHead)
    (effect : Effect s b d) (frame : Frame s b c r v) :
    let after := groupWords c (words s d) r.group
    let post := (next s m).ledger.current.base.book r.group
    headEpoch.read after = post.epoch ∧ headWrites.read after = post.writes.length ∧
      headDigest.read after = c.head r.group post := by
  simp only [groupWords,hash,generation effect,groups]
  simp only [headEpoch,headWrites,headDigest,
    Field.read,atOffset,Nat.add_zero,head,next_book,Nat.reduceMul,Nat.reducePow,Nat.div_one]
  by_cases same : r.group = (heir s).group
  · rw [same,ite_eq_left rfl]
    refine ⟨effect.epoch,effect.count,?_⟩
    change words s d (rootHead s) % 2^256 = _
    rw [Nat.mod_eq_of_lt (show words s d (rootHead s) < 2^256 from sto_lt ..)]
    exact effect.digest
  have blank (i : Nat) (hi : i < 2) : words s d (headSlot (cdw s 36) r.group + i) = 0 :=
    (effect.other _ (frame.rest same i hi)).trans (frame.blank same i hi)
  have zero := blank 0 (by decide)
  have one := blank 1 (by decide)
  simp only [headSlot,Nat.add_zero] at zero one
  simp only [ite_eq_right same,one,zero]
  refine ⟨?_,?_,?_⟩ <;> trivial

theorem heir_live (hash : c.slot = mapSlot) (effect : Effect s b d) :
    live c (words s d) (heir s) = some (managerKey s,newStamp s b) := by
  have data := effect.key
  simp only [rowData,RowData.mk.injEq] at data
  obtain ⟨id,material,scope,first,height,rights,stamp,era,rowEpoch⟩ := data
  have tag : rowEra.read (Edit.row s d (mapSlot (cdw s 68) 3)) = cdw s 36 := by
    change words s d (mapSlot (cdw s 68) 3+4) / 1 % 2^64 = _
    rw [Nat.div_one]; exact era
  have ep : Flat.Storage.rowEpoch.read (Edit.row s d (mapSlot (cdw s 68) 3)) = 0 := rowEpoch
  have signed : rowStamp.read (Edit.row s d (mapSlot (cdw s 68) 3)) = newStamp s b := by
    change sto d s.currentTarget (mapSlot (cdw s 68) 3+3) / 1 % 2^256 = _
    rw [Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..)]; exact stamp
  have fields : Edit.StoredFields s d (mapSlot (cdw s 68) 3) (rootFields s) := by
    refine ⟨?_,?_,?_,first,height,rights⟩
    · change sto d s.currentTarget (mapSlot (cdw s 68) 3) / 1 % 2^256 = _
      rw [Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..)]; exact id
    · change sto d s.currentTarget (mapSlot (cdw s 68) 3+1) / 1 % 2^256 = _
      rw [Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..)]; exact material
    · change words s d (mapSlot (cdw s 68) 3+2) / 1 % 2^160 = _
      rw [Nat.div_one]; exact scope
  have row : rowWords c (words s d) (heir s) = Edit.row s d (mapSlot (cdw s 68) 3) := by
    funext i
    simp only [rowWords,hash,rowId_heir,Storage.rows,atOffset]
    rfl
  have key : atSlot (rowWords c (words s d) (heir s)) rowKey.slot =
      Edit.row s d (mapSlot (cdw s 68) 3) := by
    funext i
    simp only [rowWords,hash,rowId_heir,Storage.rows,rowKey,atSlot,Nat.zero_add,
      Nat.add_mod_mod,Edit.row,words,sto,toB256_mod]
  have epoch : headEpoch.read (groupWords c (words s d) (heir s).group) = 0 := by
    simp only [groupWords,hash,generation effect,groups]
    simp only [headEpoch,Field.read,atOffset,Nat.reduceMul,Nat.reducePow,Nat.div_one]
    exact effect.epoch
  simp only [live,key]
  simp only [row,tag,ep,signed,epoch,generation effect,true_and,↓reduceIte]
  simp only [credential,fields.mask,fields.account,fields.depth,
    fields.id,fields.material]
  simp [rootFields,managerKey,firstKey]
  decide

private theorem next_live (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (frame : Frame s b c r v) :
    live c (words s d) r = (Agile.row (next s m) r).map (fun (k,_) => (k,newStamp s b)) := by
  rw [next_row]
  by_cases same : r = heir s
  · subst r
    rw [ite_eq_left rfl]
    exact heir_live hash effect
  rw [ite_eq_right same,Option.map_none]
  refine reset_invalidates c (words s b) (words s d) r (frame.old same) ?_ (advances auth effect)
  simp only [rowWords,hash,Storage.rows,atOffset]
  exact effect.other _ (frame.row same)

private theorem next_catalog (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (pre : RepAt c (words s b) m r v) (frame : Frame s b c r v) :
    phase c (words s d) (Agile.ident v) = (next s m).catalog v := by
  refine reset_catalog (next := .reusable (cdw s 100)) pre frame.named frame.bounded
    (advances auth effect) (effect.other _ frame.tombstone) ?_
  change words s d (c.slot (Agile.ident v) 5) % 2^64 =
    if Agile.ident v = cdw s 100 then era.read (words s d)
    else words s b (c.slot (Agile.ident v) 5) % 2^64
  split_ifs with h
  · rw [hash,h,generation effect,effect.admitted]
  rw [effect.other _ (frame.admission h)]

private theorem next_kind (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (frame : Frame s b c r v)
    (enabled : (next s m).catalog v = .enabled) :
    (profileOf c (words s d) (Agile.ident v)).oneTime = Agile.kind v := by
  change Agile.afterReset m.catalog (.reusable (cdw s 100)) v = .enabled at enabled
  have eq : v = .reusable (cdw s 100) := by
    by_contra ne
    unfold Agile.afterReset Agile.only at enabled
    split_ifs at enabled
  subst v
  have flag := effect.other _ (frame.profileFlag rfl)
  simp only [profileOf,hash,profiles,oneTime,Field.read,atOffset,Nat.reduceMul,Nat.reducePow,
    Nat.div_one,Agile.ident,flag]
  rw [auth.reusable]
  rfl

theorem preserve_reset (hash : c.slot = mapSlot) (head : c.head = Edit.historyHead)
    (auth : Authorized s b) (effect : Effect s b d)
    (pre : RepAt c (words s b) m r v) (frame : Frame s b c r v) :
    RepAt (nextCodec s b c) (words s d) (next s m) r v := by
  obtain ⟨ep,count,digest⟩ := group_fields (m := m) hash head effect frame
  refine ⟨generation effect,?_,ep,count,digest,next_live (c := c) (m := m) hash auth effect frame,
    next_catalog (c := c) hash auth effect pre frame,next_kind (c := c) (m := m) hash auth effect frame⟩
  change words s d 1 / 1 % 2^256 = (nextCodec s b c).plan (plan s)
  rw [Nat.div_one,Nat.mod_eq_of_lt (show words s d 1 < 2^256 from sto_lt ..),
    nextCodec_plan,effect.plan]

end Blanc.Lift.FlatSafeOwner.Reset
