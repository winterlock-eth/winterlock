import Flat.External.Core

/-! The journal is a specification of canonical receipts, not owner
storage. Only admissions of a new registration emit a link. -/
namespace Flat.External

open Policy Agile

abbrev Journal := List Link

def record (journal : Journal) : Option Link → Journal
  | none => journal
  | some link => link :: journal

inductive History (d : Domain) (p : Reconcile.Plan) : Agile.State → Journal → Prop where
  | start : History d p (Agile.initial p) [genesis d p]
  | next {s t e a r j} : History d p s j → Agile.step e d s a r = some t →
      History d p t (record j (emitted d (erase s) a))

def Unique (j : Journal) :=
  ∀ x ∈ j, ∀ y ∈ j, x.child = y.child → x = y

def past (s : Agile.State) (i : Ref) :=
  let now := s.ledger.current.base
  i.era ≤ now.era.height ∧ (i.era = now.era.height →
    i.epoch ≤ (now.book i.group).epoch ∧ (i.epoch = (now.book i.group).epoch →
      i.index ≤ (now.book i.group).writes.length))

variable {s t : Agile.State} {e : Env} {d : Domain} {p : Reconcile.Plan}
  {a : Action} {r : Row} {j : Journal} {l : Link}

theorem past_grows (ok : Agile.step e d s a r = some t) {i : Ref} (was : past s i) :
    past t i := by
  cases a with
  | configure _ _ => simpa only [past,(configured ok).1] using was
  | reset _ _ _ =>
    have hr := Reconcile.authorized (core_reset ok)
    have h := Nat.lt_of_le_of_lt was.1 hr.2.2.2.2.1
    unfold past
    rw [hr.2.2.2.2.2.1]
    exact ⟨Nat.le_of_lt h,fun eq => False.elim (Nat.ne_of_lt h eq)⟩
  | edit _ _ =>
    have he := Reconcile.edit_ok (core_edit ok)
    have run := Local.Run.next _ (.refl _) he.2.2
    have grow := Local.epoch_mono run i.group
    refine ⟨he.2.1.symm ▸ was.1,fun same => ?_⟩
    rw [he.2.1] at same
    obtain ⟨bound,index⟩ := was.2 same
    refine ⟨Nat.le_trans bound grow,fun current => ?_⟩
    have eq := Nat.le_antisymm grow (by rw [← current]; exact bound)
    exact Nat.le_trans (index (current.trans eq.symm)) (Local.grow run eq)

theorem advances (ok : Agile.step e d s a r = some t) (event : emitted d (erase s) a = some l) :
    ¬past s l.child ∧ past t l.child := by
  cases a with
  | configure _ _ => contradiction
  | reset c x y =>
    obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp event
    subst l
    have hr := Reconcile.authorized (core_reset ok)
    refine ⟨fun old => (Nat.not_le_of_lt hr.2.2.2.2.1) old.1,?_⟩
    simp [past,origin,hr.2.2.2.2.2.1,Reconcile.clean,Local.bootstrap,Local.Group.put]
  | edit era packet =>
    have he := Reconcile.edit_ok (core_edit ok)
    cases hop : packet.req.op with
    | retire _ => simp [emitted,hop] at event
    | set x i next =>
      cases next with
      | none => simp [emitted,hop] at event
      | some k =>
        simp only [emitted,hop,issue] at event
        obtain ⟨_,_,hl⟩ := Option.map_eq_some_iff.mp event
        subst l
        simp [past,name,erase,he.2.1,Local.written he.2.2,hop,
          Local.exact_prior he.2.2 hop,Local.result,Local.Group.put]

/-- On one canonical owner history no later event can redefine an old
registration, even after key reinstallation or a reset. -/
theorem immutable (run : History d p s j) : Unique j ∧ ∀ x ∈ j, past s x.child := by
  induction run with
  | start =>
    constructor
    · simp [Unique]
    · simp [genesis,past,origin,Agile.initial,beginAt,Recovery.idle,Reconcile.clean,
        Local.bootstrap,Local.Group.put]
  | @next s t e a r j _ ok ih =>
    cases event : emitted d (erase s) a with
    | none => exact ⟨ih.1,fun x hx => past_grows ok (ih.2 x hx)⟩
    | some link =>
      obtain ⟨fresh,now⟩ := advances ok event
      constructor
      · intro x hx y hy same
        rcases List.mem_cons.mp hx with rfl | mx <;> rcases List.mem_cons.mp hy with rfl | my
        · rfl
        · exact False.elim (fresh (same.symm ▸ ih.2 y my))
        · exact False.elim (fresh (same ▸ ih.2 x mx))
        · exact ih.1 x mx y my same
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | mx
        · exact now
        · exact past_grows ok (ih.2 x mx)

end Flat.External
