import Flat.External.Consumer
import Flat.Store.Model

/-! The reference path is newest first. A right fold computes the stamp in
installation order. Context commits to the registration name and original
group digest. Ghost digestAt is fixed for the duration of one trace. -/
namespace Flat.Stamp
open External Agile Policy

structure Item where
  child : Ref
  head : Store.Digest
  facts : Path

abbrev Opening := List Item
abbrev Mix := Store.Digest → Item → Store.Digest

def digest (mix : Mix) (xs : Opening) := xs.foldr (fun item prior => mix prior item) 0

def facts (xs : Opening) := xs.flatMap Item.facts

/-- A concrete failure of binding on the two paths compared. Includes an
ambiguous context or fact encoding and a nonempty prefix hashing to zero.
Does not postulate an injective function into a finite codomain. -/
def Bad (mix : Mix) : Opening → Opening → Prop
  | [], [] => False
  | [], b :: bs => mix (digest mix bs) b = 0
  | a :: as, [] => mix (digest mix as) a = 0
  | a :: as, b :: bs =>
    (mix (digest mix as) a = mix (digest mix bs) b ∧
      (a ≠ b ∨ digest mix as ≠ digest mix bs)) ∨ Bad mix as bs

variable {mix : Mix} {xs ys : Opening}

theorem binding (ok : digest mix xs = digest mix ys) (safe : ¬ Bad mix xs ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact False.elim (safe ok.symm)
  | cons a rest ih =>
    cases ys with
    | nil => exact False.elim (safe ok)
    | cons b tail =>
      have same : a = b := by
        apply Classical.byContradiction
        intro h
        exact safe (Or.inl ⟨ok, Or.inl h⟩)
      have next : digest mix rest = digest mix tail := by
        apply Classical.byContradiction
        intro h
        exact safe (Or.inl ⟨ok, Or.inr h⟩)
      rw [same, ih next (fun h => safe (Or.inr h))]

/-- Every new registration extends its issuer's pre-write stamp in one
operation. An absent parent is represented by the empty opening. -/
theorem extend (mix : Mix) (i : Item) (prior : Opening) :
    digest mix (i :: prior) = mix (digest mix prior) i := rfl

def Starts : Opening → Option Ref
  | [] => none
  | i :: _ => some i.child

variable {j : Journal} {p : Reconcile.Plan} {d : Domain} {s t : Agile.State}
  {e : Env} {m : Demand} {a : Approval} {f : Report}

inductive Chain (j : Journal) (head : Ref → Store.Digest) : Option Ref → Opening → Prop where
  | start : Chain j head none []
  | next {l : Link} {prior : Opening} : l ∈ j → Chain j head l.parent prior →
      Chain j head (some l.child) (⟨l.child,head l.child,l.facts⟩ :: prior)

theorem chain_start {head ref} (c : Chain j head ref xs) : Starts xs = ref := by
  cases c <;> rfl

theorem from_route (head : Ref → Store.Digest) {ref path} (r : Route j ref path) :
    ∃ actual, Chain j head ref actual ∧ facts actual = path := by
  induction r with
  | endAt => exact ⟨[],.start,rfl⟩
  | @via l i path hl same _ ih =>
    obtain ⟨prior,hc,hf⟩ := ih
    subst i
    exact ⟨_,.next hl hc,by simp [facts] at hf ⊢; exact hf⟩

/-- The witness for a live vote exists on every reference execution,
including reset and in-place rotation. The consumer only needs its digest. -/
theorem live (head : Ref → Store.Digest) (run : History d p s j)
    (ok : inspect e d (erase s) m a = some f) :
    ∃ actual, Chain j head (some f.atRow) actual ∧
      s.ledger.paths a.group a.q.id = some (facts actual) := by
  obtain ⟨path,h,route⟩ := live_path run ok
  obtain ⟨actual,c,rfl⟩ := from_route head route
  exact ⟨actual,c,h⟩

theorem faithful (actual : s.ledger.paths a.group a.q.id = some (facts xs))
    (ok : digest mix xs = digest mix ys) (safe : ¬ Bad mix xs ys) :
    s.ledger.paths a.group a.q.id = some (facts ys) := by
  rw [← binding ok safe,actual]

/-- A later installation cannot reproduce a prior registration's stamp on
the same forward trace, even with identical key material and permissions. -/
theorem no_replay {head action row link old} (run : History d p s j)
    (prior : Chain j head (some old) xs) (ok : Agile.step e d s action row = some t)
    (installed : emitted d (erase s) action = some link)
    (fresh : Starts ys = some link.child) (safe : ¬ Bad mix xs ys) :
    digest mix xs ≠ digest mix ys := by
  intro eq
  have same := chain_start prior
  rw [binding eq safe,fresh] at same
  cases prior with
  | @next l rest hl _ =>
    apply (advances ok installed).1
    rw [Option.some.inj same]
    exact (immutable run).2 l hl

end Flat.Stamp
