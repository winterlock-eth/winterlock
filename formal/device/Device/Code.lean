import Device.Funs

open Aeneas Aeneas.Std Result ControlFlow

namespace Device
open winterlock_device

/-! ## The code's values, read as the specification's -/

abbrev Dig := Aeneas.Std.Array U8 32#usize

def ops' (l : List (U64 × Dig)) : List (Nat × Dig) := l.map fun p => (p.1.val, p.2)

/-! ## Facts about the library -/

theorem if_pos' {c : Prop} [Decidable c] {α : Type} {t e : α} (h : c) : (if c then t else e) = t := by simp [h]

/-- `List.allM` of a pure equality test over two lists of one length: whether they are equal. -/
theorem allM_zip {α : Type} [DecidableEq α] (f : α × α → Result Bool) (hf : ∀ p, f p = ok (Decidable.decide (p.1 = p.2))) :
    ∀ l1 l2 : List α, l1.length = l2.length → List.allM f (List.zip l1 l2) = ok (Decidable.decide (l1 = l2)) := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases l2 <;> simp_all; rfl
  | cons x xs ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM, hf]
      by_cases hxy : x = y
      · simp [hxy, ih ys h]
      · simp [hxy]; rfl

theorem arr_eq {n : Usize} (a b : Aeneas.Std.Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (Decidable.decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  rw [if_pos' (by simp), allM_zip _ (fun ⟨x, y⟩ => by simp [UScalar.eq_equiv]) _ _ (by simp)]
  simp [Array.eq_iff]

theorem arr_ne {n : Usize} (a b : Aeneas.Std.Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (Decidable.decide (a ≠ b)) := by
  simp [core.array.equality.PartialEqArray.ne, arr_eq]

@[step]
theorem arr_eq_spec {n : Usize} (a b : Aeneas.Std.Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r = Decidable.decide (a = b) ⦄ := by
  simp [arr_eq]

@[step]
theorem arr_ne_spec {n : Usize} (a b : Aeneas.Std.Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ r => r = Decidable.decide (a ≠ b) ⦄ := by
  simp [arr_ne]

@[simp]
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

end Device
