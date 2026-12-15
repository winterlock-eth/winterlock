import FlatV.ConfigModel

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {k : Credential} {g : Local.Group}

private theorem actionWord (flag : cdw s 228 ≤ 1) :
    (if switch s == .enable then 1 else 0) = cdw s 228 := by
  rcases (show cdw s 228 = 0 ∨ cdw s 228 = 1 by omega) with zero | one
  · rw [switch,zero]; rfl
  · rw [switch,one]; rfl

/-- The order signs the registered actor stamp and the profile ID under
the active plan, including the exact switch requested in calldata. -/
theorem grant (hash : c.slot = mapSlot) (auth : Authorized s b)
    (src : RepAt c (words s b) m (actor s) (scheme k.key))
    (found : Agile.row m (actor s) = some (k,g))
    (reusable : Agile.kind (scheme k.key) = false)
    (sound : Edit.SoundFor s b e k (modelDigest s c m g) (.configure (domain s) (order s m g))) :
    modelDigest s c m g = configHash s (words s b) (targetId s) ∧
      e.verify k.key (.configure (domain s) (order s m g)) (Edit.bytesAt s 260) = true := by
  have fields := row_corresponds (s := s) (b := b) hash (rowId_actor s) rfl
  simp only [src.credential,found,Option.map_some] at fields
  obtain ⟨id,_,stamp,material,short⟩ := fields
  have plan := src.plan
  simp only [planHash,Field.read,Nat.div_one,Nat.reduceMul,Nat.reducePow] at plan
  erw [Nat.mod_eq_of_lt (sto_lt ..)] at plan
  have digest : modelDigest s c m g = configHash s (words s b) (targetId s) := by
    simp only [modelDigest,order,configHash,ident_target,rowId_actor,stamp]
    erw [actionWord auth.flag,← plan]
    rfl
  have height : Edit.keyHeight k.key = 0 := by
    cases key : k.key <;> simp [key,scheme,Agile.kind,Edit.keyHeight] at reusable ⊢
  have sameKey : Edit.issuerKey s b = Edit.signing k := by
    change Edit.SigningKey.mk (lookupData (words s b) (cdw s 4)).id
      (lookupData (words s b) (cdw s 4)).material (lookupData (words s b) (cdw s 4)).height = _
    rw [id,material,short reusable,Edit.signing,height]
  have checked := auth.approved
  rw [sameKey,← digest] at checked
  obtain ⟨_,cap,after,same,matched,reply⟩ := checked
  refine ⟨digest,?_⟩
  apply sound after _ same matched
  · rw [sliceD_length]
    exact cap
  exact reply

end Blanc.Lift.FlatSafeOwner.Config
