import FlatV.ResetModel
import FlatV.EditPermissionModel
import FlatV.EditSurvivor

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {v : Scheme}
    {k : Credential} {g : Local.Group}

structure Signer (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State)
    (k : Credential) (g : Local.Group) : Prop where
  release : k.rights.canRelease = true
  reusable : Agile.kind (scheme k.key) = false
  distinct : k.key ≠ (plan s).key
  profile : (Edit.issuerKey s b).id = Agile.ident (scheme k.key)
  material : (Edit.issuerKey s b).material = keyMaterial k.key
  height : (Edit.issuerKey s b).height = 0
  advance : m.ledger.current.base.era.height < (plan s).height
  digest : ∀ role, modelDigest s c m g role = resetHash s (words s b) role

private theorem reusable (valid : k.valid = true) (permit : k.rights.canRelease = true) :
    Agile.kind (scheme k.key) = false := by
  obtain ⟨key,r⟩ := k
  cases key with
  | reusable => rfl
  | wots =>
    cases hs : r.scope <;> simp [Credential.valid,hs,Credential.treeFor] at valid
    obtain ⟨_,rights⟩ := valid
    subst r
    simp [Rights.canRelease,payment] at permit

private theorem digest_eq (hash : c.slot = mapSlot) (head : c.head = Edit.historyHead)
    (src : RepAt c (words s b) m (actor s) v)
    (stamp : (Edit.lookup s b 4).stamp = c.stamp m.ledger (actor s) g) (role : Nat) :
    modelDigest s c m g role = resetHash s (words s b) role := by
  have ph := src.plan
  have dig := src.digest
  have ep := src.groupEpoch
  have count := src.writes
  simp only [Flat.Storage.planHash,Field.read,Nat.div_one,Nat.reduceMul,Nat.reducePow] at ph
  erw [Nat.mod_eq_of_lt (sto_lt ..)] at ph
  simp only [modelDigest,consent,rowId_heir,rowId_actor,← ph,← stamp]
  simp only [resetHash,resetHeadSlot,actor,headSlot,groupWords,hash,head,groups,era,
    headDigest,headEpoch,headWrites,Field.read,atOffset,Nat.add_zero,
    Nat.reduceMul,Nat.reducePow,Nat.div_one] at dig ep count ⊢
  erw [Nat.mod_eq_of_lt (sto_lt ..)] at dig
  rw [← dig,← ep,← count]
  rfl

/-- A successful release requires a live recoverer or a live manager.
Reachability rules out a payment-only tree in either role. -/
theorem signer (fork : CoveredFork s.benvStat.fork) (hash : c.slot = mapSlot)
    (head : c.head = Edit.historyHead) (src : RepAt c (words s b) m (actor s) v)
    (history : ∃ p, Agile.Run (domain s) (Agile.initial p) m) (auth : Authorized s b) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Signer s b c m k g := by
  have power : (Edit.lookup s b 4).rights = 32 ∨ (Edit.lookup s b 4).rights.testBit 0 = true := by
    rcases auth.power with recover|manage
    · exact .inl recover
    exact .inr (Edit.manager_checked fork auth.signer manage).1
  have corr := row_corresponds (s := s) (b := b) hash (rowId_actor s) rfl
  cases found : Agile.row m (actor s) with
  | none =>
    simp only [src.credential,found,Option.map_none] at corr
    rw [show Edit.lookup s b 4 = blank from corr] at power
    exact ((by decide : ¬ (blank.rights = 32 ∨ blank.rights.testBit 0 = true)) power).elim
  | some pair =>
    obtain ⟨k,g⟩ := pair
    simp only [src.credential,found,Option.map_some] at corr
    obtain ⟨id,_,stamp,material,height⟩ := corr
    obtain ⟨_,h⟩ := history
    have valid := Agile.registered h (actor s).group (actor s).id k g found
    have release := Edit.actor_can_release hash src found power
    have reuse := reusable valid release
    refine ⟨k,g,rfl,release,reuse,?_,id,material,height reuse,?_,digest_eq hash head src stamp⟩
    · intro same
      rw [same] at id material
      rcases auth.distinct with h | h
      · exact h id
      exact h material
    rw [← src.generation]
    simp only [era,Field.read,Nat.div_one,Nat.reduceMul,Nat.reducePow]
    exact auth.advance

end Blanc.Lift.FlatSafeOwner.Reset
