import FlatV.ConfigModel

/-! A configuration changes the scheme catalog while keeping the observed
row and group intact. Only the slots read by this query need separation. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 250000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {r : Agile.Row} {v : Scheme}

/-- Retirement writes one tombstone. Enabling writes the profile and admission. -/
def Untouched (s : Sevm) (j : Nat) : Prop :=
  if cdw s 228 = 0 then j % 2^256 ≠ mapSlot (targetId s) 6 % 2^256
  else Outside (targetId s) j

structure Frame (s : Sevm) (b : Devm) (c : Codec) (r : Agile.Row) (v : Scheme) : Prop where
  era : Untouched s 0
  plan : Untouched s 1
  row : ∀ i, i < 5 → Untouched s (mapSlot (rowId r) 3 + i)
  head : ∀ i, i < 2 → Untouched s (headSlot (Flat.Storage.era.read (words s b)) r.group + i)
  admission : Agile.ident v ≠ targetId s → Untouched s (c.slot (Agile.ident v) 5)
  tombstone : Agile.ident v ≠ targetId s → Untouched s (c.slot (Agile.ident v) 6)
  profileFlag : Agile.ident v ≠ targetId s → Untouched s (c.slot (Agile.ident v) 4 + 5)
  named : Agile.ident v = targetId s → v = target s

theorem Effect.other (effect : Effect s b d) (j : Nat) (away : Untouched s j) :
    words s d j = words s b j := by
  unfold Effect at effect
  unfold Untouched at away
  split_ifs at effect away
  · rw [effect,wrRetire,ite_eq_right away]
  exact enable_other effect.write j away

private theorem target_fields (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (sep : cdw s 228 ≠ 0 → Separated (targetId s)) :
    phase c (words s d) (targetId s) = Agile.switchPhase (switch s) ∧
      (Agile.switchPhase (switch s) = .enabled →
        (profileOf c (words s d) (targetId s)).oneTime = Agile.kind (target s)) := by
  unfold Effect at effect
  unfold switch
  split_ifs at effect ⊢ with off
  · have marked : words s d (mapSlot (targetId s) 6) % 256 = 1 := by
      rw [effect,wrRetire,ite_eq_left rfl]
      exact low_put (n := 8) (by decide)
    refine ⟨ban _ _ _ ?_,fun h => nomatch h⟩
    rw [hash,retired,marked]
    decide
  have enabled := stored auth.adapter auth.dependency auth.oneTime effect.write (sep off)
  have clear : words s d (mapSlot (targetId s) 6) % 256 = 0 := by rw [enabled.tombstone,auth.live]
  have tag : words s d (mapSlot (targetId s) 5) % 2^64 = era.read (words s d) := by
    rw [enabled.admitted]
    simp only [era,Field.read,enabled.era,Nat.reduceMul,Nat.pow_zero,Nat.div_one]
  constructor
  · simp only [phase,hash,retired,admitted,clear,tag,ne_eq,not_true_eq_false,↓reduceIte,
      Agile.switchPhase]
  intro _
  rw [profileOf_evm _ hash,enabled.profile,kind_target]

private theorem catalog_fields (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (sep : cdw s 228 ≠ 0 → Separated (targetId s))
    (frame : Frame s b c r v) (pre : RepAt c (words s b) m r v)
    (generation : era.read (words s d) = era.read (words s b)) :
    phase c (words s d) (Agile.ident v) = (next s m).catalog v ∧
      ((next s m).catalog v = .enabled →
        (profileOf c (words s d) (Agile.ident v)).oneTime = Agile.kind v) := by
  by_cases same : Agile.ident v = targetId s
  · obtain rfl := frame.named same
    simp only [next,ident_target,↓reduceIte]
    exact target_fields hash auth effect sep
  have ne : v ≠ target s := by
    intro eq
    exact same ((congrArg Agile.ident eq).trans (ident_target s))
  simp only [next,ite_eq_right ne]
  constructor
  · rw [← pre.catalog]
    simp only [phase,generation,retired,admitted,effect.other _ (frame.admission same),
      effect.other _ (frame.tombstone same)]
    rfl
  intro on
  rw [← pre.kindOf on]
  simp only [profileOf,oneTime,Field.read,profiles,atOffset,effect.other _ (frame.profileFlag same)]

theorem preserve (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (sep : cdw s 228 ≠ 0 → Separated (targetId s)) (frame : Frame s b c r v)
    (pre : RepAt c (words s b) m r v) : RepAt c (words s d) (next s m) r v := by
  have generation : era.read (words s d) = era.read (words s b) := by
    simp only [Field.read,era,effect.other 0 frame.era]
  have plan : planHash.read (words s d) = planHash.read (words s b) := by
    simp only [Field.read,planHash,effect.other 1 frame.plan]
  have head : ∀ i, i < 2 → groupWords c (words s d) r.group i = groupWords c (words s b) r.group i := by
    intro i hi
    simp only [groupWords,generation,hash,groups,atOffset]
    exact effect.other _ (frame.head i hi)
  have row : ∀ i, i < 5 → rowWords c (words s d) r i = rowWords c (words s b) r i := by
    intro i hi
    simp only [rowWords,hash,atOffset]
    exact effect.other _ (frame.row i hi)
  obtain ⟨catalog,kind⟩ := catalog_fields hash auth effect sep frame pre generation
  refine ⟨generation.trans pre.generation,plan.trans pre.plan,?_,?_,?_,?_,catalog,kind⟩
  · refine Eq.trans ?_ pre.groupEpoch
    simp only [headEpoch,Field.read,head 1 (by decide)]
  · refine Eq.trans ?_ pre.writes
    simp only [headWrites,Field.read,head 1 (by decide)]
  · refine Eq.trans ?_ pre.digest
    simp only [headDigest,Field.read,head 0 (by decide)]
  refine Eq.trans ?_ pre.credential
  simp only [live,generation]
  simp only [credential,rowKey,atSlot,Field.read,rowEra,rowEpoch,headEpoch,rowStamp,rights,
    scope,height,start,profile,material,Nat.zero_add,Nat.reducePow,Nat.reduceMod,head 1 (by decide),
    row 0 (by decide),row 1 (by decide),row 2 (by decide),row 3 (by decide),row 4 (by decide)]

end Blanc.Lift.FlatSafeOwner.Config
