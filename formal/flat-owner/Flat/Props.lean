import Flat.Model

namespace Flat

variable {w : World} {o : Nat} {d : Bool} {s t u : State} {c : Call} {i : Nat} {e : Entry}

/-- Successful changes authenticate against the old state, including the
target's expected binding. -/
theorem authorized (h : step w o d s c = some t) :
    ∃ a, s.atId c.op.actor = some a ∧ s.atId c.op.target = c.op.before ∧
      allowed d a c.op = true ∧
      w.verify a.cred.key (.edit o (s.counter + 1) a.gen c.op) c.sig = true ∧
      newKeyOk w o (s.counter + 1) a.gen c = true ∧ t = write s c.op := by
  unfold step at h
  split at h
  · contradiction
  · rename_i a ha
    split at h
    · rename_i ok
      exact ⟨a, ha, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, (Option.some.inj h).symm⟩
    · contradiction

theorem possession {k : Credential} {v pk : Nat} (h : step w o d s c = some t)
    (hk : c.op.after = some k) (hr : k.key = .reusable v pk) :
    ∃ a, s.atId c.op.actor = some a ∧
      w.verify k.key (.accept o (s.counter + 1) a.gen c.op) c.accept = true := by
  obtain ⟨a, ha, _, _, _, ok, _⟩ := authorized h
  simp [newKeyOk, hk, hr] at ok
  exact ⟨a, ha, by rw [hr]; exact ok.2⟩

theorem self_rotate (ha : allowed d e c.op = true) (hi : c.op.actor = c.op.target) :
    ∃ k, c.op.after = some k ∧ e.cred.rights.rotateSelf = true ∧ k.rights = e.cred.rights := by
  cases hk : c.op.after <;> simp [allowed, hi, hk] at ha ⊢
  exact ha

theorem unchanged (h : step w o d s c = some t) (hi : i ≠ c.op.target) :
    t.atId i = s.atId i := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := authorized h
  simp [write, hi]

theorem counter (h : step w o d s c = some t) : t.counter = s.counter + 1 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := authorized h
  rfl

theorem Steps.monotone (h : Steps w o d s t) : s.counter ≤ t.counter := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ _ hs ih => rw [counter hs]; omega

/-- A new entry anywhere has the new generation. -/
theorem fresh (h : step w o d s c = some t) (ht : t.atId i = some e) :
    s.atId i = some e ∨
      (i = c.op.target ∧ c.op.after = some e.cred ∧ e.gen = s.counter + 1) := by
  by_cases hi : i = c.op.target
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := authorized h
    cases hk : c.op.after <;> simp [write, hi, hk] at ht
    subst e
    exact .inr ⟨hi, rfl, rfl⟩
  · exact .inl ((unchanged h hi).symm.trans ht)

def Manager (s : State) : Prop :=
  ∃ i a, s.atId i = some a ∧ a.cred.rights.manage = true

/-- The signer can retain management by rotating itself, or can change
another row. A limited issuer can only fill an empty row. -/
theorem manager_survives (h : step w o d s c = some t) (hm : Manager s) : Manager t := by
  obtain ⟨a, ha, hb, hp, _, _, he⟩ := authorized h
  by_cases hi : c.op.actor = c.op.target
  · obtain ⟨k, hk, _, hr⟩ := self_rotate hp hi
    obtain ⟨j, x, hj, hx⟩ := hm
    by_cases hjt : j = c.op.target
    · rw [hi] at ha
      rw [hjt, ha] at hj
      cases Option.some.inj hj
      exact ⟨c.op.target, ⟨k, s.counter + 1⟩, by simp [he, write, hk], by simpa [hr] using hx⟩
    · exact ⟨j, x, (unchanged h hjt).trans hj, hx⟩
  · simp only [allowed, ite_eq_right hi, Bool.or_eq_true] at hp
    rcases hp with hmgr | hissue
    · exact ⟨_, a, (unchanged h hi).trans ha, hmgr⟩
    · obtain ⟨j, x, hj, hx⟩ := hm
      have empty : c.op.before = none := by
        cases hh : c.op.before <;> simp [canIssue, hh] at hissue ⊢
      have hne : j ≠ c.op.target := by
        intro heq
        rw [heq, hb, empty] at hj
        contradiction
      exact ⟨j, x, (unchanged h hne).trans hj, hx⟩

structure Inv (s : State) : Prop where
  manager : Manager s
  bound : ∀ i e, s.atId i = some e → e.gen ≤ s.counter
  valid : ∀ i e, s.atId i = some e → e.cred.valid = true

theorem initial (id v pk : Nat) : Inv (init id v pk) := by
  constructor
  · exact ⟨id, ⟨⟨.reusable v pk, { manage := true, rotateSelf := true }⟩, 0⟩,
      by simp [init], rfl⟩
  · intro j a ha
    simp only [init] at ha
    split at ha <;> first | contradiction | cases Option.some.inj ha; exact Nat.le_refl _
  · intro j a ha
    simp only [init] at ha
    split at ha <;> first | contradiction | cases Option.some.inj ha; rfl

theorem preserve (hs : Inv s) (h : step w o d s c = some t) : Inv t := by
  refine ⟨manager_survives h hs.manager, ?_, ?_⟩
  · intro j a ha
    rw [counter h]
    rcases fresh h ha with hold | ⟨_, _, hg⟩
    · exact Nat.le_succ_of_le (hs.bound j a hold)
    · exact Nat.le_of_eq hg
  · intro j a ha
    rcases fresh h ha with hold | ⟨_, hk, _⟩
    · exact hs.valid j a hold
    · obtain ⟨_, _, _, _, _, ok, _⟩ := authorized h
      simp only [newKeyOk, hk, Bool.and_eq_true] at ok
      exact ok.1

theorem reachable {id v pk : Nat} (h : Steps w o d (init id v pk) s) : Inv s := by
  induction h with
  | refl => exact initial ..
  | tail _ _ hs ih => exact preserve ih hs

theorem counts_only {q : Query} (h : counts w o s q = true) :
    ∃ a, s.atId q.id = some a ∧ q.gen = a.gen ∧
      permits a.cred.rights q = true ∧ check w o a.cred.key q = true := by
  cases he : s.atId q.id <;> simp [counts, he] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2⟩

def Holds (s : State) (i g : Nat) := ∃ a, s.atId i = some a ∧ a.gen = g

theorem never_returns {g : Nat} (hg : g ≤ s.counter) (gone : ¬ Holds s i g)
    (h : Steps w o d s t) : ¬ Holds t i g := by
  induction h with
  | refl => exact gone
  | tail c prev hs ih =>
    rintro ⟨a, ha, hgen⟩
    rcases fresh hs ha with hold | ⟨_, _, hn⟩
    · exact ih ⟨a, hold, hgen⟩
    · have := prev.monotone
      omega

theorem retirement {q : Query} (hs : Inv s) (old : counts w o s q = true)
    (past : Steps w o d s t) (gone : ¬ Holds t q.id q.gen) (future : Steps w o d t u) :
    counts w o u q = false := by
  obtain ⟨a, ha, hg, _⟩ := counts_only old
  have bound : q.gen ≤ t.counter := hg ▸ Nat.le_trans (hs.bound _ _ ha) past.monotone
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨b, hb, hbgen, _⟩ := counts_only hc
  exact never_returns bound gone future ⟨b, hb, hbgen.symm⟩

end Flat
