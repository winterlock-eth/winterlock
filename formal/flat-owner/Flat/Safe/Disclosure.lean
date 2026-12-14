/-! D6 uses 48 base-16 digits with sum 431. At digit zero the signature
contains the chain's original value. Count these positions only. This
says nothing about computational difficulty of forging or inverting. -/
namespace Flat.Safe.Disclosure

abbrev Digits := List (Fin 16)
def starts (x : Digits) := (x.filter (· == 0)).length
def Valid (x : Digits) := x.length = 48 ∧ (x.map Fin.val).sum = 431

theorem capacity (x : Digits) :
    (x.map Fin.val).sum + 15 * starts x ≤ 15 * x.length := by
  induction x with
  | nil => simp [starts]
  | cons a xs ih =>
    unfold starts at ih ⊢
    by_cases h : a = 0
    · simp [h]; omega
    · simp [h]; omega

theorem one_signature {x : Digits} (valid : Valid x) : starts x ≤ 19 := by
  have bound := capacity x
  unfold Valid at valid
  omega

def either : Digits → Digits → Nat
  | a :: xs, b :: ys => (if a = 0 ∨ b = 0 then 1 else 0) + either xs ys
  | _, _ => 0

theorem union_bound (x y : Digits) : either x y ≤ starts x + starts y := by
  induction x generalizing y with
  | nil => simp [either]
  | cons a xs ih =>
    cases y with
    | nil => simp [either]
    | cons b ys =>
      have bound := ih ys
      unfold starts at bound ⊢
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
        simp [either,ha,hb] <;> omega

/-- At least ten chain positions show no original value directly across
the pair. This is not a bound in security bits. -/
theorem two_signatures {x y : Digits} (a : Valid x) (b : Valid y) :
    either x y ≤ 38 ∧ 10 ≤ 48 - either x y := by
  have first := one_signature a
  have second := one_signature b
  have both := union_bound x y
  omega

end Flat.Safe.Disclosure
