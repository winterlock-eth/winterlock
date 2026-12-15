import FlatV.GuardReference

namespace Blanc.Lift.FlatSafeOwner.Guard.Tests
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {allow : Allow} {profile stamp : Word} {cap : Nat} {xs : List Link}
    {bs : Bytes} {x y : Link}

theorem tx_revert (zero : fact 5 profile.val = 0) :
    preview allow cap profile stamp bs = none := by simp [preview,zero]

theorem tx_denied (nz : fact 5 profile.val ≠ 0) (deny : allow (fact 5 profile.val) = false) :
    preview allow cap profile stamp bs = some false := by simp [preview,nz,deny]

theorem current_extra (nz : fact 5 profile.val ≠ 0) (extra : bs ≠ []) :
    preview allow 0 profile stamp bs = some false := by simp [preview,nz,extra]

theorem malformed (positive : 0 < cap) (nz : fact 5 profile.val ≠ 0)
    (bad : bs.length = 0 ∨ bs.length%96 ≠ 0 ∨ cap*96 < bs.length) :
    preview allow cap profile stamp bs = some false := by
  have fail : decode cap bs = none := by
    unfold decode
    rw [ite_eq_right (by omega)]
  simp [preview,nz,Nat.ne_of_gt positive,fail]

theorem partial_link (nz : fact 5 profile.val ≠ 0) (short : bs.length = 95) :
    preview allow 1 profile stamp bs = some false :=
  malformed (by decide) nz (by omega)

theorem maximum (size : xs.length = 256) : decode 256 (encode xs) = some xs := by
  apply decode_iff.mpr
  exact ⟨rfl,size.le,.inr (by intro eq; rw [eq] at size; contradiction)⟩

theorem over (nz : fact 5 profile.val ≠ 0) (size : xs.length = 257) :
    preview allow 256 profile stamp (encode xs) = some false :=
  malformed (by decide) nz (by rw [encode_length,size]; decide)

theorem authority_denied (deny : allow x.authority = false) :
    scan allow stamp 0 (x :: xs) = some false := by simp [scan,allowed,deny]

theorem acceptance_denied (present : x.acceptance ≠ 0) (deny : allow x.acceptance = false) :
    scan allow stamp 0 (x :: xs) = some false := by simp [scan,allowed,present,deny]

theorem absent (permit : allow x.authority = true) (missing : x.acceptance = 0)
    (nonzero : bind 0 x ≠ 0) :
    scan allow (bind 0 x) 0 [x] = some true := by
  simp [scan,allowed,permit,missing,nonzero]

theorem bind_revert (permit : allowed allow x = true) (zero : bind 0 x = 0) :
    scan allow stamp 0 (x :: xs) = none := by simp [scan,permit,zero]

theorem mismatch (positive : 0 < cap) (nz : fact 5 profile.val ≠ 0)
    (nonempty : xs ≠ []) (size : xs.length ≤ cap)
    (valid : Nonzero 0 xs) (wrong : xs.foldl bind 0 ≠ stamp) :
    preview allow cap profile stamp (encode xs) = some false := by
  have scan_denies (prior : Word) (ls : List Link) (h : Nonzero prior ls)
      (neq : ls.foldl bind prior ≠ stamp) : scan allow stamp prior ls = some false := by
    induction ls generalizing prior with
    | nil => simpa [scan] using neq
    | cons l rest ih =>
      rw [Nonzero] at h
      rw [scan]
      split
      · rw [ite_eq_right h.1]
        exact ih _ h.2 neq
      · rfl
  have decoded : decode cap (encode xs) = some xs := decode_iff.mpr ⟨rfl,size,.inr nonempty⟩
  simp [preview,nz,Nat.ne_of_gt positive,decoded,scan_denies 0 xs valid wrong]

/-- The expected order is x then y. A swapped pair cannot pass unless
the two distinct bind inputs collide, or a zero sentinel is ambiguous. -/
theorem reordered (nz : fact 5 profile.val ≠ 0) (distinct : x ≠ y)
    (safe : ¬ Bad [y,x] [x,y]) (valid : Nonzero 0 [y,x]) :
    preview allow 2 profile (bind (bind 0 x) y) (encode [y,x]) = some false := by
  refine mismatch (by decide) nz (by simp) (by simp) valid ?_
  intro eq
  have same := binding (xs := [y,x]) (ys := [x,y]) eq.symm safe
  exact distinct (List.cons.inj same).1.symm

end Blanc.Lift.FlatSafeOwner.Guard.Tests
