import Flat.Store.Model

namespace Flat.Store
variable {h : Hash} {s : Table} {b : Local.Book} {r : Local.Request}

@[simp] theorem put (h : Hash) (x : Local.Group) (i : Nat) (k : Option Credential) :
    compress h (x.put i k) = append h (compress h x) i k := rfl

@[simp] theorem epoch (h : Hash) (x : Local.Group) : (compress h x).epoch = x.epoch := by
  rcases x with ⟨e, writes⟩
  induction writes with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨i, k⟩
    exact ih

@[simp] theorem length (h : Hash) (x : Local.Group) :
    (compress h x).length = x.writes.length := by
  rcases x with ⟨e, writes⟩
  induction writes with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨i, k⟩
    exact congrArg Nat.succ ih

theorem initial (h : Hash) (g i v pk : Nat) :
    Represents h (Local.bootstrap g i v pk) (start h g i v pk) := by
  constructor
  · intro j
    by_cases hj : j = g <;> simp [Local.bootstrap, start, write, hj, result] <;> rfl
  · intro j l
    by_cases hj : j = g <;> by_cases hl : l = i <;>
      simp [start, read, write, Local.bootstrap, Local.Group.put, Local.Group.get,
        row, Local.lookup, hj, hl, result, Option.filter] <;> rfl
  · intro j l a x hx
    by_cases hj : j = g <;> by_cases hl : l = i <;>
      simp [start, write, hj, hl] at hx ⊢
    rw [← hx.2]; exact Nat.le_refl _

theorem same_result (h : Hash) (op : Local.Op) :
    result h (encodeOp h op) = compress h (Local.result op) := by cases op <;> rfl

theorem header_after (rep : Represents h b s) (j : Nat) :
    (write h s (encode h r)).head j = compress h (Local.commit b r j) := by
  by_cases hj : j = r.target <;> simp [Local.commit, write, encode, hj, same_result, rep.header]

theorem epoch_grows (rep : Represents h b s)
    (ok : Local.expectedState (b r.target) r.op = true) (j : Nat) :
    (s.head j).epoch ≤ ((write h s (encode h r)).head j).epoch := by
  rw [header_after rep, rep.header, epoch, epoch]
  by_cases hj : j = r.target
  · subst j
    cases hop : r.op <;> simp [Local.expectedState, hop] at ok <;>
      simp [Local.commit, Local.result, hop, Local.Group.put, ok]
  · simp [Local.commit, hj]

theorem old_rows_hidden (rep : Represents h b s) {g i : Nat} :
    (s.raw g i).filter (fun x => decide (x.2.epoch = (s.head g).epoch + 1)) = none := by
  cases hr : s.raw g i with
  | none => rfl
  | some pair =>
    rcases pair with ⟨a, x⟩
    have lt := Nat.lt_succ_of_le (rep.past g i a x hr)
    simp [Option.filter, Nat.ne_of_lt lt]

theorem preserved (rep : Represents h b s) (ok : Local.expectedState (b r.target) r.op = true) :
    Represents h (Local.commit b r) (write h s (encode h r)) := by
  refine ⟨header_after rep, ?_, ?_⟩
  · intro j l
    by_cases hj : j = r.target
    · subst j
      cases hop : r.op with
      | retire n =>
        simp [Local.expectedState, hop] at ok
        have hidden := old_rows_hidden (g := r.target) (i := l) rep
        rw [rep.header, epoch, ok] at hidden
        simpa [Local.commit, hop, Local.result, read, write, encode, encodeOp, result,
          row, Local.Group.get, Local.lookup, fresh] using hidden
      | set x i k =>
        simp [Local.expectedState, hop] at ok
        by_cases hi : l = i
        · subst l
          cases k <;> simp [read, encode, encodeOp, hop, write, result, Local.commit,
            Local.result, row, Local.Group.get, Local.Group.put, Local.lookup, Option.filter] <;> rfl
        · have before := rep.lookup r.target l
          unfold read at before
          rw [rep.header, epoch, ok] at before
          simpa [read, write, encode, hop, encodeOp, hi, result, append,
            Local.commit, Local.result, row, Local.get_other _ _ hi] using before
    · have before := rep.lookup j l
      cases hop : r.op <;>
        simpa [read, write, encode, encodeOp, hop, hj, Local.commit] using before
  · intro j l a x hx
    have le := epoch_grows rep ok j
    by_cases hj : j = r.target
    · subst j
      cases hop : r.op with
      | retire n =>
        simp only [write, encode, encodeOp, hop] at hx
        exact Nat.le_trans (rep.past _ _ _ _ hx) le
      | set prev i k =>
        by_cases hi : l = i
        · subst l
          cases k <;> simp [write, encode, encodeOp, hop] at hx
          rw [← hx.2]
          simp [write, encode, encodeOp, hop]
        · simp [write, encode, encodeOp, hop, hi] at hx
          exact Nat.le_trans (rep.past _ _ _ _ hx) le
    · cases hop : r.op <;> simp [write, encode, encodeOp, hop, hj] at hx <;>
        exact Nat.le_trans (rep.past _ _ _ _ hx) le

end Flat.Store
