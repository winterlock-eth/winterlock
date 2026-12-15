import Keylog.Run

/-!
# Reservations in one store and across independent stores

A name can stand for a one-time key and a value for its digest. Reserving a name
atomically in one store suffices even with overlapping requests. Two stores that
have no shared state can each release a different value for the same name.
-/

namespace Keylog

variable {K V : Type} [DecidableEq K] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- At most one value per name. `Safe s` is `OnePer s.out`. -/
def OnePer (l : List (K × V)) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2

theorem OnePer.sub {l m : List (K × V)} (h : OnePer m) (hs : ∀ a ∈ l, a ∈ m) : OnePer l :=
  fun a ha b hb he => h a (hs a ha) b (hs b hb) he

theorem safe_iff (s : St K V) : Safe s ↔ OnePer s.out := Iff.rfl

/-- A separate check followed by an unconditional write. -/
def splitStore : Signer := ⟨.plain, .afterAppend, false, .storage, .firstWins, false⟩

/-- The append itself tests that the name is still free. No external lock is assumed. -/
def reservation : Signer := ⟨.ifAbsent, .afterAppend, false, .storage, .firstWins, false⟩

theorem reservation_safe {s0 s : St K V} (h0 : Start reservation s0) (hr : Reach reservation s0 s) : Safe s :=
  safe_of_storage_ifAbsent rfl rfl h0 hr

/-- Any subset of the outputs of a safe run also binds each name to one value. -/
theorem released_subset_one {s : St K V} (h : Safe s) {released : List (K × V)}
    (hs : ∀ a ∈ released, a ∈ s.out) : OnePer released :=
  OnePer.sub h hs

/-- Two concurrent checks can both pass before either write. -/
theorem splitStore_unsafe : ∃ s, Reach splitStore (⟨[], [], false, [], []⟩ : St Nat Nat) s ∧ ¬ Safe s := by
  let r1 : Req Nat Nat := ⟨0, 1, .checked true⟩
  let r2 : Req Nat Nat := ⟨0, 2, .checked true⟩
  let a1 : Req Nat Nat := ⟨0, 1, .appended⟩
  let a2 : Req Nat Nat := ⟨0, 2, .appended⟩
  have t1 : Step splitStore ⟨[], [], false, [], []⟩ ⟨[], [], false, [r1], []⟩ :=
    Step.check _ 0 1 rfl (by decide) (Or.inl rfl)
  have t2 : Step splitStore ⟨[], [], false, [r1], []⟩ ⟨[], [], false, [r1, r2], []⟩ :=
    Step.check _ 0 2 rfl (by decide) (Or.inl rfl)
  have t3 : Step splitStore ⟨[], [], false, [r1, r2], []⟩ ⟨[(0, 1)], [(0, 1)], false, [r2, a1], []⟩ :=
    Step.append _ r1 (by decide) rfl (by decide)
  have t4 : Step splitStore ⟨[(0, 1)], [(0, 1)], false, [r2, a1], []⟩
      ⟨[(0, 1), (0, 2)], [(0, 1), (0, 2)], false, [a1, a2], []⟩ :=
    Step.append _ r2 (by decide) rfl (by decide)
  have t5 : Step splitStore ⟨[(0, 1), (0, 2)], [(0, 1), (0, 2)], false, [a1, a2], []⟩
      ⟨[(0, 1), (0, 2)], [(0, 1), (0, 2)], false, [a2], [(0, 1)]⟩ :=
    Step.release _ a1 (by decide) (Or.inl rfl) (by decide)
  have t6 : Step splitStore ⟨[(0, 1), (0, 2)], [(0, 1), (0, 2)], false, [a2], [(0, 1)]⟩
      ⟨[(0, 1), (0, 2)], [(0, 1), (0, 2)], false, [], [(0, 1), (0, 2)]⟩ :=
    Step.release _ a2 (by decide) (Or.inl rfl) (by decide)
  refine ⟨_, .step (.step (.step (.step (.step (.step .refl t1) t2) t3) t4) t5) t6, ?_⟩
  intro h
  have := h (0, 1) (by decide) (0, 2) (by decide) rfl
  simp at this

/-- Every policy allows a single fresh reservation and its release from an empty store. -/
theorem release_one (p : Signer) (v : Nat) :
    Reach p (⟨[], [], false, [], []⟩ : St Nat Nat) ⟨[(0, v)], [(0, v)], false, [], [(0, v)]⟩ := by
  let r : Req Nat Nat := ⟨0, v, .checked true⟩
  let a : Req Nat Nat := ⟨0, v, .appended⟩
  let empty : St Nat Nat := ⟨[], [], false, [], []⟩
  have noneSeen (rs : List (Req Nat Nat)) : lookup (p.seen { empty with reqs := rs }) 0 = none := by
    unfold Signer.seen
    cases p.reads <;> rfl
  have t1 : Step p empty ⟨[], [], false, [r], []⟩ := by
    have h := Step.check (p := p) empty 0 v rfl (fun _ => rfl) (Or.inl (noneSeen []))
    have hn : lookup (p.seen empty) 0 = none := noneSeen []
    rw [hn] at h
    simpa [empty, r] using h
  have t2 : Step p ⟨[], [], false, [r], []⟩ ⟨[(0, v)], [(0, v)], false, [a], []⟩ := by
    have h := Step.append (p := p) ⟨[], [], false, [r], []⟩ r (List.mem_singleton_self _) rfl
      (fun _ => noneSeen [r])
    simpa [r, a] using h
  have t3 : Step p ⟨[(0, v)], [(0, v)], false, [a], []⟩ ⟨[(0, v)], [(0, v)], false, [], [(0, v)]⟩ := by
    have h := Step.release (p := p) ⟨[(0, v)], [(0, v)], false, [a], []⟩ a (List.mem_singleton_self _)
      (Or.inl rfl) (fun _ => by simp [a, lookup])
    simpa [a] using h
  exact .step (.step (.step .refl t1) t2) t3

/-- Even two individually safe runs of the same policy, including `app`, can disagree. -/
theorem independentStores_unsafe (p : Signer) :
    ∃ s1 s2 : St Nat Nat, Reach p ⟨[], [], false, [], []⟩ s1 ∧ Reach p ⟨[], [], false, [], []⟩ s2 ∧
      Safe s1 ∧ Safe s2 ∧ ¬ OnePer (s1.out ++ s2.out) := by
  refine ⟨_, _, release_one p 1, release_one p 2, ?_, ?_, ?_⟩
  · simp [Safe]
  · simp [Safe]
  intro h
  have := h (0, 1) (by decide) (0, 2) (by decide) rfl
  simp at this

end Keylog
