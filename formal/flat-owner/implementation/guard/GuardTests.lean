import FlatV.GuardReference

namespace Blanc.Lift.FlatSafeOwner.Guard.Tests
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {allow : Allow} {profile root : Word} {cap : Nat} {xs : List Link}
    {bs : Bytes} {x y : Link}

theorem tx_revert (zero : fact 5 profile.val = 0) :
    preview allow cap profile root bs = none := by simp [preview,zero]

theorem tx_denied (nz : fact 5 profile.val ≠ 0) (deny : allow (fact 5 profile.val) = false) :
    preview allow cap profile root bs = some false := by simp [preview,nz,deny]

theorem current_extra (nz : fact 5 profile.val ≠ 0) (extra : bs ≠ []) :
    preview allow 0 profile root bs = some false := by simp [preview,nz,extra]

theorem malformed (positive : 0 < cap) (nz : fact 5 profile.val ≠ 0)
    (bad : bs.length = 0 ∨ bs.length%128 ≠ 0 ∨ cap*128 < bs.length) :
    preview allow cap profile root bs = some false := by
  have fail : decode cap bs = none := by
    unfold decode
    rw [ite_eq_right (by omega)]
  simp [preview,nz,Nat.ne_of_gt positive,fail]

theorem partial_link (nz : fact 5 profile.val ≠ 0) (short : bs.length = 127) :
    preview allow 1 profile root bs = some false :=
  malformed (by decide) nz (by omega)

theorem maximum (size : xs.length = 256) : decode 256 (encode xs) = some xs := by
  apply decode_iff.mpr
  exact ⟨rfl,size.le,.inr (by intro eq; rw [eq] at size; contradiction)⟩

theorem over (nz : fact 5 profile.val ≠ 0) (size : xs.length = 257) :
    preview allow 256 profile root (encode xs) = some false :=
  malformed (by decide) nz (by rw [encode_length,size]; decide)

theorem authority_denied (deny : allow x.authority = false) :
    scan allow root 0 (x :: xs) = some false := by simp [scan,allowed,deny]

theorem acceptance_denied (present : x.acceptance ≠ 0) (deny : allow x.acceptance = false) :
    scan allow root 0 (x :: xs) = some false := by simp [scan,allowed,present,deny]

theorem absent (permit : allow x.authority = true) (missing : x.acceptance = 0)
    (valid : timely allow x.height x.authority = true)
    (nz : (step 0 x).stamp ≠ 0) (nzRoot : (step 0 x).root ≠ 0) :
    scan allow (step 0 x).root 0 [x] = some true := by
  simp [scan,allowed,within,permit,valid,missing,nz,nzRoot]

theorem bind_revert (permit : allowed allow x = true) (time : within allow x = true)
    (zero : (step 0 x).stamp = 0 ∨ (step 0 x).root = 0) :
    scan allow root 0 (x :: xs) = none := by simp [scan,permit,time,zero]

theorem late_authority (limit : allow.cutoff x.authority ≠ 0)
    (late : (allow.cutoff x.authority).val ≤ x.height.val) :
    scan allow root 0 (x :: xs) = some false := by
  simp [scan,within,timely,limit,Nat.not_lt_of_le late]

theorem late_acceptance (present : x.acceptance ≠ 0) (limit : allow.cutoff x.acceptance ≠ 0)
    (late : (allow.cutoff x.acceptance).val ≤ x.height.val) :
    scan allow root 0 (x :: xs) = some false := by
  simp [scan,within,timely,present,limit,Nat.not_lt_of_le late]

theorem mismatch (positive : 0 < cap) (nz : fact 5 profile.val ≠ 0)
    (nonempty : xs ≠ []) (size : xs.length ≤ cap)
    (valid : Nonzero 0 xs) (wrong : (xs.foldl step 0).root ≠ root) :
    preview allow cap profile root (encode xs) = some false := by
  have scan_denies (prior : Prefix) (ls : List Link) (h : Nonzero prior ls)
      (neq : (ls.foldl step prior).root ≠ root) : scan allow root prior ls = some false := by
    induction ls generalizing prior with
    | nil => simpa [scan] using neq
    | cons l rest ih =>
      rw [Nonzero] at h
      rw [scan]
      split
      · rw [ite_eq_right (not_or_intro h.1.1 h.1.2)]
        exact ih _ h.2 neq
      · rfl
  have decoded : decode cap (encode xs) = some xs := decode_iff.mpr ⟨rfl,size,.inr nonempty⟩
  simp [preview,nz,Nat.ne_of_gt positive,decoded,scan_denies 0 xs valid wrong]

/-- The expected order is x then y. A swapped pair cannot pass unless
the two distinct bind inputs collide, or a zero sentinel is ambiguous. -/
theorem reordered (nz : fact 5 profile.val ≠ 0) (distinct : x ≠ y)
    (safe : ¬ Bad [y,x] [x,y]) (valid : Nonzero 0 [y,x]) :
    preview allow 2 profile (step (step 0 x) y).root (encode [y,x]) = some false := by
  refine mismatch (by decide) nz (by simp) (by simp) valid ?_
  intro eq
  have same := binding (xs := [y,x]) (ys := [x,y]) eq.symm safe
  exact distinct (List.cons.inj same).1.symm

end Blanc.Lift.FlatSafeOwner.Guard.Tests
