import Flat.Reconcile.Props

/-! The reference model permits arbitrary increasing natural heights. A finite
era field restricts which of those resets fit. Keep the same authority, signatures
and group checks on each chain. -/
namespace Flat.Reconcile.Bounded

variable {o n m k a b : Nat} {s t u v : State} {w w' : Rules} {c d : Consent}

/-- Both the absolute uint64 limit and the relative jump limit apply. -/
abbrev Step (old next : Nat) : Prop :=
  old < next ∧ next < 2^64 ∧ next - old ≤ 2^32

def checked (w : Rules) (o n : Nat) (s : State) (c : Consent) : Option State :=
  if Step s.era.height c.next.height then reset w o n s c else none

theorem checked_iff :
    checked w o n s c = some t ↔ Step s.era.height c.next.height ∧ reset w o n s c = some t := by
  unfold checked
  split
  · rename_i h
    exact ⟨fun ok => ⟨h, ok⟩, And.right⟩
  · rename_i h
    exact ⟨fun ok => by contradiction, fun ok => (h ok.1).elim⟩

theorem terminal (last : s.era.height = 2^64 - 1) : checked w o n s c = none := by
  have stop : ¬ Step s.era.height c.next.height := by unfold Step; omega
  simp only [checked, stop, ↓reduceIte]

/-- Only the reset constructor counts, regardless of edits or failed submissions. -/
inductive Trace (o n : Nat) : State → State → Nat → Prop where
  | start (s : State) : Trace o n s s 0
  | change {s t u : State} {w : Rules} {p : Local.Packet} {domain : Plan} {k : Nat} :
      Trace o n s t k → edit w o t domain p = some u → Trace o n s u k
  | reconcile {s t u : State} {w : Rules} {c : Consent} {k : Nat} :
      Trace o n s t k → checked w o n t c = some u → Trace o n s u (k + 1)

/-- The ordinary model's authority and replay results still apply to this subset. -/
theorem forget (h : Trace o n s t k) : Run o n s t := by
  induction h with
  | start => exact .refl _
  | change _ act ih => exact .change ih act
  | reconcile _ act ih => exact .reconcile ih (checked_iff.mp act).2

theorem height_bound (h : Trace o n s t k) :
    t.era.height ≤ s.era.height + k * 2^32 := by
  induction h with
  | start => simp
  | change _ act ih => rwa [(edit_ok act).2.1]
  | reconcile _ act ih =>
    obtain ⟨step,ok⟩ := checked_iff.mp act
    rw [(authorized ok).2.2.2.2.2.1, Nat.succ_mul]
    unfold Step at step
    simp only [clean]
    omega

/-- Starting at era one, even maximal jumps cannot exhaust the era space
in fewer than 2^32 successful resets. -/
theorem exhaustion (h : Trace o n s t k) (start : s.era.height = 1)
    (last : t.era.height = 2^64 - 1) : 2^32 ≤ k := by
  have bound := height_bound h
  omega

/-- A common height exists exactly when the higher era can increase and
the lagging chain can reach at least one beyond that higher era. -/
theorem common_iff :
    (∃ h, Step a h ∧ Step b h) ↔ max a b + 1 < 2^64 ∧ max a b - min a b < 2^32 := by
  constructor
  · rintro ⟨h, ha, hb⟩
    unfold Step at ha hb
    omega
  · intro gaps
    exact ⟨max a b + 1, by unfold Step; omega⟩

/-- For the smallest common height, authorization on both chains suffices.
Only the resulting book and plan coincide. Each chain keeps its own history. -/
theorem converge (hl : reset w o n s c = some t) (hr : reset w' o m u d = some v)
    (same : c.next = d.next)
    (height : c.next.height = max s.era.height u.era.height + 1)
    (room : max s.era.height u.era.height + 1 < 2^64)
    (gap : max s.era.height u.era.height - min s.era.height u.era.height < 2^32) :
    checked w o n s c = some t ∧ checked w' o m u d = some v ∧ t = v := by
  refine ⟨checked_iff.mpr ⟨?_, hl⟩, checked_iff.mpr ⟨?_, hr⟩, Reconcile.converge hl hr same⟩
  · unfold Step
    omega
  · rw [← same]
    unfold Step
    omega

end Flat.Reconcile.Bounded
