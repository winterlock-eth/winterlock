import FlatV.InitMember
import FlatV.EditJournal

/-! The first registration has no predecessor. Its journal reference
identifies the first write of group zero in the newly deployed member. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {msg : Msg} {post : Devm} {pk : Nat}

/-- The genesis link of a member created with key `pk`: the origin of era 1's plan,
no parent, the bootstrap fact for the genesis profile. -/
def bootstrapLink (s : Sevm) (pk : Nat) :=
  External.genesis (FlatSafeOwner.domain s) (firstPlan genesisId (keyOf pk))

/-- Replay starts with the empty journal. Only the plan and group head
for the genesis reference are needed. -/
theorem genesis_replay {s : Sevm} {plans : Nat → Nat} {heads : Stamp.Heads}
    (plan : plans 1 = planWord 1 0 lsfId pk)
    (head : (heads (bootstrapLink s pk).child).val = headWord pk) :
    let l := bootstrapLink s pk
    (Stamp.replay (FlatSafeOwner.Edit.mix s plans) heads [l] (some l.child)).val = stampWord s pk := by
  let l := bootstrapLink s pk
  have replay : Stamp.replay (FlatSafeOwner.Edit.mix s plans) heads [l] (some l.child) =
      FlatSafeOwner.Edit.mix s plans 0 (Stamp.item heads l) := by
    simp only [Stamp.replay,List.foldr_cons,List.foldr_nil,Stamp.update,↓reduceIte]
  dsimp only
  rw [replay]
  simp only [l,bootstrapLink,External.genesis,External.origin,firstPlan,FlatSafeOwner.Edit.mix,Stamp.item,
    Reconcile.Plan.key,scheme,Agile.ident] at head ⊢
  rw [head,plan]
  rfl

/-- The nonzero stamp committed by both installation events is the
one reconstructed from the genesis link at the selected plan and head. -/
theorem Installed.replay_logs (h : Installed msg post pk) {plans : Nat → Nat} {heads : Stamp.Heads}
    (plan : plans 1 = planWord 1 0 lsfId pk)
    (head : (heads (bootstrapLink (frame msg) pk).child).val = headWord pk) :
    let l := bootstrapLink (frame msg) pk
    let value := (Stamp.replay (FlatSafeOwner.Edit.mix (frame msg) plans) heads [l] (some l.child)).val
    value = stampWord (frame msg) pk ∧ post.logs = announceLogs (frame msg) pk ∧ value ≠ 0 := by
  dsimp only
  rw [genesis_replay plan head]
  exact ⟨rfl,h.logs,h.root⟩

/-- The selected journal starts in agreement with every live row. -/
theorem Installed.journal {head : Nat → Local.Group → Nat} (h : Installed msg post pk)
    {plans : Nat → Nat} {heads : Stamp.Heads}
    (plan : plans 1 = planWord 1 0 lsfId pk)
    (hd : (heads (bootstrapLink (frame msg) pk).child).val = headWord pk) :
    let first := firstPlan genesisId (keyOf pk)
    let j := [bootstrapLink (frame msg) pk]
    External.History (FlatSafeOwner.domain (frame msg)) first (Agile.initial first) j ∧
      FlatSafeOwner.Edit.Linked (frame msg) (codec (frame msg) pk head) (Agile.initial first) plans heads j := by
  refine ⟨.start,?_⟩
  intro r a g live
  rw [initial_row] at live
  split at live
  · rename_i same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj live)
    obtain ⟨group,id⟩ := same
    refine ⟨h.root,?_⟩
    simp only [FlatSafeOwner.Edit.refAt,External.name,group,id]
    exact genesis_replay plan hd
  contradiction

end Blanc.Lift.Init.Member
