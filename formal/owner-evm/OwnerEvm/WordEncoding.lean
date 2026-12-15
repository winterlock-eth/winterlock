import OwnerEvm.Norm

/-! Fixed-width encoding shared by the statement and registration proofs. -/
namespace OwnerEvm

/-- Numbers as 32-byte words, one after another. -/
def words : List Nat → List Nat
  | [] => []
  | x :: xs => be 32 x ++ words xs

/-! ## Words -/

theorem be_inj (k x y : Nat) (hx : x < 256 ^ k) (hy : y < 256 ^ k) (h : be k x = be k y) : x = y := by
  induction k generalizing x y with
  | zero => rw [Nat.pow_zero] at hx hy; omega
  | succ k ih =>
    rw [be_succ, be_succ] at h
    obtain ⟨hd, hm⟩ := List.append_inj' h rfl
    rw [List.singleton_inj] at hm
    have := ih (x / 256) (y / 256) (by rw [Nat.pow_succ] at hx; omega) (by rw [Nat.pow_succ] at hy; omega) hd
    omega

theorem words_length (xs : List Nat) : (words xs).length = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [words, List.length_append, be_length, ih, List.length_cons]; omega

theorem words_inj (xs ys : List Nat) (hx : ∀ x ∈ xs, x < 2 ^ 256) (hy : ∀ y ∈ ys, y < 2 ^ 256)
    (h : words xs = words ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := congrArg List.length h; simp only [words_length, List.length_cons, List.length_nil] at this; omega
  | cons x xs ih =>
    cases ys with
    | nil => have := congrArg List.length h; simp only [words_length, List.length_cons, List.length_nil] at this; omega
    | cons y ys =>
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [be_length, be_length])
      have hxy := be_inj 32 x y (by have := hx x (List.mem_cons_self ..); norm_num at this ⊢; omega)
        (by have := hy y (List.mem_cons_self ..); norm_num at this ⊢; omega) h1
      rw [hxy, ih ys (fun a ha => hx a (List.mem_cons_of_mem _ ha)) (fun a ha => hy a (List.mem_cons_of_mem _ ha)) h2]

end OwnerEvm
