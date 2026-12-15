import FlatV.EditModel

/-! Storage observations across one edit. Only the edited row and its group
head change. A sibling still sees the same epoch and installation prefix. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 175000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {g : Local.Group}

/-- Separation for the specific words observed by one representation query. -/
structure Frame (s : Sevm) (b : Devm) (c : Codec) (r : Agile.Row) (v : Scheme) : Prop where
  row : r ≠ target s → ∀ i, i < 5 → Untouched s b (mapSlot (rowId r) 3 + i)
  rest : r.group ≠ (target s).group → ∀ i, i < 2 →
    Untouched s b (headSlot (era.read (words s b)) r.group + i)
  admission : Untouched s b (c.slot (Agile.ident v) 5)
  tombstone : Untouched s b (c.slot (Agile.ident v) 6)
  profileFlag : Untouched s b (c.slot (Agile.ident v) 4 + 5)

theorem HeadEffect.era_eq (effect : HeadEffect s b d) :
    Flat.Storage.era.read (words s d) = Flat.Storage.era.read (words s b) := by
  simp only [Field.read,Flat.Storage.era,words,effect.era]

private theorem target_head (effect : HeadEffect s b d) (hash : c.slot = mapSlot) :
    let before := groupWords c (words s b) (target s).group
    let after := groupWords c (words s d) (target s).group
    headEpoch.read after = headEpoch.read before ∧
      headWrites.read after = headWrites.read before + 1 ∧
      headDigest.read after = writeHash s (words s b) := by
  have epoch := effect.epoch
  have count := effect.count
  have digest := effect.digest
  simp only [groupWords,hash,effect.era_eq]
  simp only [groups,headEpoch,headWrites,headDigest,Field.read,atOffset,Nat.add_zero]
  simp only [target,words,editHeadSlot,oldEpoch,newCount,era,Nat.reduceMul,Nat.reducePow,
    Nat.div_one] at epoch count digest ⊢
  refine ⟨epoch,count,?_⟩
  rw [sto_mod]
  exact digest

private theorem group_fields (pre : RepAt c (words s b) m r v)
    (effect : HeadEffect s b d) (hash : c.slot = mapSlot) (sep : Frame s b c r v)
    (head : c.head (target s).group (Local.result (changeRequest s d m g).op) =
      writeHash s (words s b)) :
    let after := groupWords c (words s d) r.group
    let post := (updated s d m g).ledger.current.base.book r.group
    headEpoch.read after = headEpoch.read (groupWords c (words s b) r.group) ∧
      headEpoch.read after = post.epoch ∧ headWrites.read after = post.writes.length ∧
      headDigest.read after = c.head r.group post := by
  by_cases same : r.group = (target s).group
  · have eq : (updated s d m g).ledger.current.base.book r.group =
        Local.result (changeRequest s d m g).op := by
      simp only [updated,Local.commit,changeRequest,same,↓reduceIte]
    obtain ⟨epoch,count,digest⟩ := target_head effect hash
    rw [←same] at epoch count digest
    dsimp only
    rw [eq]
    refine ⟨epoch,?_,?_,?_⟩
    · rw [epoch,pre.groupEpoch,same]
      rfl
    · rw [count,pre.writes,same]
      rfl
    · rw [digest,same,head]
  have eq : (updated s d m g).ledger.current.base.book r.group = m.ledger.current.base.book r.group := by
    simp only [updated,Local.commit,changeRequest,ite_eq_right same]
  have keep : ∀ i, i < 2 → groupWords c (words s d) r.group i = groupWords c (words s b) r.group i := by
    intro i hi
    simp only [groupWords,effect.era_eq,hash,groups,atOffset]
    exact effect.frame _ (sep.rest same i hi)
  dsimp only
  rw [eq,←pre.groupEpoch,←pre.writes,←pre.digest]
  simp only [headEpoch,headWrites,headDigest,Field.read,keep 0 (by decide),keep 1 (by decide),
    and_self]

theorem updated_other (ne : r ≠ target s) :
    Agile.row (updated s d m g) r = Agile.row m r := by
  by_cases same : r.group = (target s).group
  · have diff : r.id ≠ (target s).id := by
      intro id
      exact ne (congrArg₂ Agile.Row.mk same id)
    simp only [Agile.row,updated,Local.commit,changeRequest,same,↓reduceIte,Local.result,
      Local.get_other _ _ diff]
  simp only [Agile.row,updated,Local.commit,changeRequest,ite_eq_right same]

private theorem live_other (effect : HeadEffect s b d) (hash : c.slot = mapSlot)
    (sep : Frame s b c r v) (ne : r ≠ target s)
    (epoch : headEpoch.read (groupWords c (words s d) r.group) =
      headEpoch.read (groupWords c (words s b) r.group)) :
    live c (words s d) r = live c (words s b) r := by
  have keep : ∀ i, i < 5 → rowWords c (words s d) r i = rowWords c (words s b) r i := by
    intro i hi
    simp only [rowWords,hash,atOffset]
    exact effect.frame _ (sep.row ne i hi)
  simp only [live,effect.era_eq,epoch]
  simp only [credential,rowKey,atSlot,Field.read,rowEra,rowEpoch,rowStamp,rights,scope,
    height,start,profile,material,Nat.zero_add,Nat.reducePow,Nat.reduceMod,
    keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),keep 3 (by decide),keep 4 (by decide)]

theorem preserve_edit {stamp : Ledger → Agile.Row → Local.Group → Nat}
    (pre : RepAt c (words s b) m r v) (effect : HeadEffect s b d) (hash : c.slot = mapSlot)
    (sep : Frame s b c r v)
    (head : c.head (target s).group (Local.result (changeRequest s d m g).op) =
      writeHash s (words s b))
    (stable : r ≠ target s → ∀ k h, Agile.row m r = some (k,h) →
      stamp (updated s d m g).ledger r h = c.stamp m.ledger r h)
    (install : live c (words s d) (target s) =
      (Agile.row (updated s d m g) (target s)).map
        (fun (k,h) => (k,stamp (updated s d m g).ledger (target s) h))) :
    RepAt { c with stamp := stamp } (words s d) (updated s d m g) r v := by
  obtain ⟨epoch,ep,count,digest⟩ := group_fields pre effect hash sep head
  have keep : ∀ i, Untouched s b i → words s d i = words s b i := effect.frame
  refine ⟨effect.era_eq.trans pre.generation,?_,ep,count,digest,?_,?_,?_⟩
  · have plan : words s d 1 = words s b 1 := effect.plan
    exact Eq.trans (by simp only [planHash,Field.read,plan]) pre.plan
  · change live c (words s d) r = _
    by_cases same : r = target s
    · subst r
      exact install
    rw [live_other effect hash sep same epoch,pre.credential,updated_other same]
    cases old : Agile.row m r with
    | none => rfl
    | some pair =>
      obtain ⟨k,h⟩ := pair
      simp only [Option.map_some,stable same k h old]
  · change phase c (words s d) (Agile.ident v) = m.catalog v
    rw [←pre.catalog]
    simp only [phase,effect.era_eq,retired,admitted,keep _ sep.admission,keep _ sep.tombstone]
    rfl
  · intro enabled
    change (profileOf c (words s d) (Agile.ident v)).oneTime = _
    rw [←pre.kindOf enabled]
    simp only [profileOf,oneTime,Field.read,profiles,atOffset,keep _ sep.profileFlag]

end Blanc.Lift.FlatSafeOwner.Edit
