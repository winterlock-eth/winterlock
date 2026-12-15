import FlatV.EditOpening
import FlatV.InitStorage

/-! The first registration has no predecessor. Its journal reference
identifies the first write of group zero in the newly deployed member. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (stamp digest planWord)
set_option autoImplicit false
set_option maxHeartbeats 650000

def bootstrapLink (s : Sevm) (p : Profile) (pk : Nat) :=
  External.genesis (domain s) (firstPlan (profileHash p) pk)

/-- Replay starts with the empty journal. Only the plan and group head
for the genesis reference are needed. -/
theorem genesis_replay {s : Sevm} {p : Profile} {pk : Nat}
    {plans : Nat → Nat} {heads : Stamp.Heads}
    (plan : plans 1 = planWord (firstPlan (profileHash p) pk))
    (head : (heads (bootstrapLink s p pk).child).val = digest p pk) :
    let l := bootstrapLink s p pk
    (Stamp.replay (Edit.mix s plans) heads [l] (some l.child)).val = stamp s p pk := by
  let l := bootstrapLink s p pk
  have replay : Stamp.replay (Edit.mix s plans) heads [l] (some l.child) =
      Edit.mix s plans 0 (Stamp.item heads l) := by
    simp only [Stamp.replay,List.foldr_cons,List.foldr_nil,Stamp.update,↓reduceIte]
  dsimp only
  rw [replay]
  simp only [l,bootstrapLink,External.genesis, External.origin,firstPlan,Edit.mix,Stamp.item,Reconcile.Plan.key,scheme,Agile.ident] at head ⊢
  rw [head, plan]
  rfl

end Blanc.Lift.Init.Member
