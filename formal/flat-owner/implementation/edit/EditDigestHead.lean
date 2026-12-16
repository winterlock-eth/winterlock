import FlatV.EditCalls

/-! The group head an edit commits to and advances: `_head(era(), target >> 64)`,
which is group 0's computed genesis head in era 1 while its stored head is untouched. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {s : Sevm} {b d : Devm}

/-- `_head(era(), dest >> 64)` in the state `b`. -/
def headOf (s : Sevm) (b : Devm) (dest : Nat) : HeadWords :=
  let w := sto b s.currentTarget
  headWords w (genesisMaterial s b) (eraWord w) (dest / 2^64 % 2^64)

/-- The slot of the target group's head in the current era. -/
def editHeadSlot (s : Sevm) (w : Nat → Nat) := headSlot (eraWord w) (cdw s 36 / 2^64 % 2^64)

theorem headOf_state {a : Devm} {dest : Nat} (h : a.state = b.state) : headOf s a dest = headOf s b dest := by
  unfold headOf
  rw [sto_state h, genesisMaterial_state h]

theorem headWords_bounds (w : Nat → Nat) (pk e g : Nat) (hw : w (headSlot e g) < 2^256) :
    (headWords w pk e g).digest < 2^256 ∧ (headWords w pk e g).epoch < 2^64 ∧
      (headWords w pk e g).writes < 2^64 := by
  unfold headWords
  dsimp only
  split
  · exact ⟨Hk_lt _, by dsimp only; decide, by dsimp only; decide⟩
  · exact ⟨hw, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem headOf_bounds (s : Sevm) (b : Devm) (dest : Nat) :
    (headOf s b dest).digest < 2^256 ∧ (headOf s b dest).epoch < 2^64 ∧ (headOf s b dest).writes < 2^64 :=
  headWords_bounds _ _ _ _ (sto_lt _ _ _)

end Blanc.Lift.FlatSafeOwner.Edit
