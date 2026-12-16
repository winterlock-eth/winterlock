import Flat.Agile.Deadline
import Flat.External.Update

/-! History dated by block timestamp (`Winterlock.history.v3`, contract
05870c16). Each installation records the block time of the call that made
it, the same time its deadline was checked against. The genesis link
carries the creation time. The registration stamp never sees a time, so it
stays predictable before inclusion. The dated root of a row hashes the
issuer's dated root, the new stamp and the time.

No order on block times is assumed by `History`, the dated root or its
binding: the order of a history comes from the hash chain, so blocks that
share a time, or a time that runs early, change nothing there. `Clocked`
adds the one clock hypothesis a chain gives (block times never decrease)
and shows that dated paths then run forward in time. -/
namespace Flat.Dated

open External Agile Policy

/-- An installation link and the block time at which it was installed. -/
abbrev Entry := Link × Nat
abbrev Journal := List Entry

def record (j : Journal) (now : Nat) : Option Link → Journal
  | none => j
  | some l => (l, now) :: j

def links (j : Journal) : External.Journal := j.map Prod.fst

/-- One owner's history with calls carrying deadlines. Each step has its own
block time. -/
inductive History (d : Domain) (p : Reconcile.Plan) : Agile.State → Journal → Prop where
  | start (created : Nat) : History d p (Agile.initial p) [(genesis d p, created)]
  | next {s t : Agile.State} {e : Deadline.Env} {now : Nat} {a : Deadline.Action}
      {r : Agile.Row} {j : Journal} :
      History d p s j → Deadline.step e d now s a r = some t →
      History d p t (record j now (emitted d (erase s) (Deadline.plain a)))

/-- The same history under the explicit clock hypothesis: block times never
decrease along the chain (they may repeat). The last index is the latest time. -/
inductive Clocked (d : Domain) (p : Reconcile.Plan) : Agile.State → Journal → Nat → Prop where
  | start (created : Nat) : Clocked d p (Agile.initial p) [(genesis d p, created)] created
  | next {s t : Agile.State} {e : Deadline.Env} {before now : Nat} {a : Deadline.Action}
      {r : Agile.Row} {j : Journal} :
      Clocked d p s j before → before ≤ now → Deadline.step e d now s a r = some t →
      Clocked d p t (record j now (emitted d (erase s) (Deadline.plain a))) now

/-- `Registration.date`: H("Winterlock.history.v3", prior root, stamp, block time). -/
abbrev Date := Store.Digest → Store.Digest → Nat → Store.Digest

/-- A dated opening, newest first: each installation's stamp and time. -/
abbrev Opening := List (Store.Digest × Nat)

def root (date : Date) (xs : Opening) : Store.Digest :=
  xs.foldr (fun x prior => date prior x.1 x.2) 0

/-- A concrete binding failure on the two openings compared, including a
nonempty prefix dated to zero (the contract reverts on a zero root). -/
def Bad (date : Date) : Opening → Opening → Prop
  | [], [] => False
  | [], b :: bs => date (root date bs) b.1 b.2 = 0
  | a :: as, [] => date (root date as) a.1 a.2 = 0
  | a :: as, b :: bs =>
    (date (root date as) a.1 a.2 = date (root date bs) b.1 b.2 ∧
      (a ≠ b ∨ root date as ≠ root date bs)) ∨ Bad date as bs

abbrev Table := Option Ref → Store.Digest

/-- The owner's write on installation: read the issuer's dated root, hash
in the new stamp and the block time. -/
def update (date : Date) (stamps db : Table) (x : Entry) : Table :=
  fun i => if i = some x.1.child then date (db x.1.parent) (stamps (some x.1.child)) x.2 else db i

def replay (date : Date) (stamps : Table) (j : Journal) : Table :=
  j.foldr (fun x db => update date stamps db x) (fun _ => 0)

def Correct (date : Date) (stamps : Table) (j : Journal) (db : Table) :=
  db none = 0 ∧ ∀ x ∈ j, db (some x.1.child) = date (db x.1.parent) (stamps (some x.1.child)) x.2

/-- A dated path from a registration back to bootstrap, newest first. -/
inductive Chain (j : Journal) : Option Ref → List (Ref × Nat) → Prop where
  | start : Chain j none []
  | next {l : Link} {time : Nat} {prior : List (Ref × Nat)} :
      (l, time) ∈ j → Chain j l.parent prior → Chain j (some l.child) ((l.child, time) :: prior)

def opening (stamps : Table) (xs : List (Ref × Nat)) : Opening :=
  xs.map fun x => (stamps (some x.1), x.2)

variable {d : Domain} {p : Reconcile.Plan} {s t : Agile.State} {j : Journal}
  {date : Date} {stamps db : Table} {xs ys : Opening} {now : Nat}

theorem links_record (j : Journal) (now : Nat) (x : Option Link) :
    links (record j now x) = External.record (links j) x := by
  cases x <;> rfl

/-- The stamp journal ignores the times: every stamp result applies. -/
theorem forget (run : History d p s j) : External.History d p s (links j) := by
  induction run with
  | start => exact .start
  | next _ ok ih => rw [links_record]; exact .next ih (Deadline.lands ok).2

theorem clocked_history (run : Clocked d p s j now) : History d p s j := by
  induction run with
  | start created => exact .start created
  | next _ _ ok ih => exact .next ih ok

/-- An installation's dated time is at most every deadline the installing
call signed. -/
theorem within_deadline {e : Deadline.Env} {a : Deadline.Action} {r : Agile.Row}
    (ok : Deadline.step e d now s a r = some t) : ∀ x ∈ a.deadlines, now ≤ x :=
  (Deadline.lands ok).1

theorem binding (ok : root date xs = root date ys) (safe : ¬ Bad date xs ys) : xs = ys := by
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
      have next : root date rest = root date tail := by
        apply Classical.byContradiction
        intro h
        exact safe (Or.inl ⟨ok, Or.inr h⟩)
      rw [same, ih next (fun h => safe (Or.inr h))]

/-- Replaying the same stamps at other times, or other stamps at the same
times, gives another dated root unless the hash fails on these two openings. -/
theorem moves (ne : xs ≠ ys) (safe : ¬ Bad date xs ys) : root date xs ≠ root date ys :=
  fun eq => ne (binding eq safe)

/-- In particular the same path replayed at other block times (HISTORY.md:
same stamps, another dated root). -/
theorem retimed {xs ys : List (Ref × Nat)} (times : xs.map Prod.snd ≠ ys.map Prod.snd)
    (safe : ¬ Bad date (opening stamps xs) (opening stamps ys)) :
    root date (opening stamps xs) ≠ root date (opening stamps ys) := by
  apply moves _ safe
  intro eq
  apply times
  have h := congrArg (List.map Prod.snd) eq
  simpa [opening, List.map_map, Function.comp_def] using h

theorem preserve {e : Deadline.Env} {a : Deadline.Action} {r : Agile.Row} {l : Link}
    (run : History d p s j) (ok : Deadline.step e d now s a r = some t)
    (event : emitted d (erase s) (Deadline.plain a) = some l)
    (correct : Correct date stamps j db) :
    Correct date stamps ((l, now) :: j) (update date stamps db (l, now)) := by
  have past := forget run
  have fresh := (advances (Deadline.lands ok).2 event).1
  have stable : ∀ i, Stamp.earlier s i → update date stamps db (l, now) i = db i := by
    intro i before
    unfold update
    split
    · rename_i eq; exact False.elim (fresh (before _ eq))
    · rfl
  constructor
  · simpa [update] using correct.1
  intro x mem
  rcases List.mem_cons.mp mem with rfl | old
  · rw [stable _ (Stamp.parent_before past event)]
    simp [update]
  · have member : x.1 ∈ links j := List.mem_map_of_mem old
    have prior : Stamp.earlier s (some x.1.child) := by
      intro i eq
      rw [← Option.some.inj eq]
      exact (immutable past).2 x.1 member
    rw [stable _ prior, stable _ (Stamp.parents past x.1 member)]
    exact correct.2 x old

/-- The incrementally maintained dated roots agree with every entry. -/
theorem consistent (date : Date) (stamps : Table) (run : History d p s j) :
    Correct date stamps j (replay date stamps j) := by
  induction run with
  | start =>
    constructor
    · rfl
    intro x mem
    simp at mem
    subst x
    simp [replay, update, genesis]
  | @next s t e now a r j prior ok ih =>
    cases event : emitted d (erase s) (Deadline.plain a) with
    | none => simpa [record, event] using ih
    | some l =>
      simp only [record]
      exact preserve prior ok event ih

theorem stored {ref : Option Ref} {xs : List (Ref × Nat)} (correct : Correct date stamps j db)
    (chain : Chain j ref xs) : db ref = root date (opening stamps xs) := by
  induction chain with
  | start => exact correct.1
  | @next l time prior mem _ ih =>
    rw [correct.2 (l, time) mem, ih]
    rfl

/-- Every stamp path is a dated path: each link has a recorded time. -/
theorem timed {h : Stamp.Heads} {ref : Option Ref} {xs : Stamp.Opening}
    (c : Stamp.Chain (links j) h ref xs) :
    ∃ ys, Chain j ref ys ∧ ys.map Prod.fst = xs.map Stamp.Item.child := by
  induction c with
  | start => exact ⟨[], .start, rfl⟩
  | @next l prior mem _ ih =>
    obtain ⟨ys, chain, same⟩ := ih
    obtain ⟨⟨l', time⟩, entry, eq⟩ := List.mem_map.mp mem
    simp only at eq
    subst eq
    exact ⟨(l'.child, time) :: ys, .next entry chain, by simp [same]⟩

/-- End-to-end: the dated root the owner maintains at a live approval's row
opens to an actual dated path, and any other opening with that root is the
same unless the date hash fails on the two openings. The stamps come from
the deadline-free stamp replay. -/
theorem checked (date : Date) (mix : Stamp.Mix) (h : Stamp.Heads) (run : History d p s j)
    {e : Agile.Env} {m : Demand} {a : Approval} {f : Report}
    (ok : inspect e d (erase s) m a = some f) :
    let stamps := Stamp.replay mix h (links j)
    ∃ actual, Chain j (some f.atRow) actual ∧
      replay date stamps j (some f.atRow) = root date (opening stamps actual) ∧
      ∀ given, replay date stamps j (some f.atRow) = root date given →
        ¬ Bad date (opening stamps actual) given → given = opening stamps actual := by
  intro stamps
  obtain ⟨path, c, _⟩ := Stamp.live h (forget run) ok
  obtain ⟨actual, chain, _⟩ := timed c
  have eq := stored (consistent date stamps run) chain
  exact ⟨actual, chain, eq, fun given matched safe => (binding (eq.symm.trans matched) safe).symm⟩

/-! Under the clock hypothesis. -/

theorem clock_bound (run : Clocked d p s j now) : ∀ x ∈ j, x.2 ≤ now := by
  induction run with
  | start => intro x mem; simp at mem; subst x; exact Nat.le_refl _
  | @next s t e before now a r j _ le _ ih =>
    intro x mem
    cases event : emitted d (erase s) (Deadline.plain a) with
    | none =>
      simp only [record, event] at mem
      exact Nat.le_trans (ih x mem) le
    | some l =>
      simp only [record, event, List.mem_cons] at mem
      rcases mem with rfl | old
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih x old) le

/-- The journal, newest first, never goes up in time. -/
theorem newest_first (run : Clocked d p s j now) : j.Pairwise fun x y => y.2 ≤ x.2 := by
  induction run with
  | start => simp
  | @next s t e before now a r j prior le _ ih =>
    cases event : emitted d (erase s) (Deadline.plain a) with
    | none => simpa [record, event] using ih
    | some l =>
      simp only [record]
      exact List.Pairwise.cons (fun y mem => Nat.le_trans (clock_bound prior y mem) le) ih

/-- An issuer was installed no later than anything it issued. -/
theorem ancestors (run : Clocked d p s j now) :
    ∀ x ∈ j, ∀ y ∈ j, some y.1.child = x.1.parent → y.2 ≤ x.2 := by
  induction run with
  | start =>
    intro x hx y _ same
    simp at hx
    subst x
    simp [genesis] at same
  | @next s t e before now a r j prior le ok ih =>
    have past := forget (clocked_history prior)
    cases event : emitted d (erase s) (Deadline.plain a) with
    | none => simpa [record, event] using ih
    | some l =>
      have fresh := (advances (Deadline.lands ok).2 event).1
      simp only [record]
      intro x hx y hy same
      rcases List.mem_cons.mp hx with rfl | ox <;> rcases List.mem_cons.mp hy with rfl | oy
      · exact False.elim (fresh (Stamp.parent_before past event _ same.symm))
      · exact Nat.le_trans (clock_bound prior y oy) le
      · exact False.elim (fresh (Stamp.parents past x.1 (List.mem_map_of_mem ox) _ same.symm))
      · exact ih x ox y oy same

theorem chain_bound (run : Clocked d p s j now) {ref : Option Ref} {xs : List (Ref × Nat)}
    (c : Chain j ref xs) : ∀ x ∈ j, x.1.parent = ref → ∀ b ∈ xs, b.2 ≤ x.2 := by
  induction c with
  | start => intro _ _ _ b mem; simp at mem
  | @next l time prior mem _ ih =>
    intro x hx parent b hb
    have head : time ≤ x.2 := ancestors run x hx (l, time) mem parent.symm
    rcases List.mem_cons.mp hb with rfl | older
    · exact head
    · exact Nat.le_trans (ih (l, time) mem rfl b older) head

/-- Under the clock hypothesis a dated path runs back in time from the live
row to bootstrap. Without it the path is still the same path. -/
theorem chain_sorted (run : Clocked d p s j now) {ref : Option Ref} {xs : List (Ref × Nat)}
    (c : Chain j ref xs) : xs.Pairwise fun x y => y.2 ≤ x.2 := by
  induction c with
  | start => simp
  | @next l time prior mem c ih =>
    exact List.Pairwise.cons (fun b hb => chain_bound run c (l, time) mem rfl b hb) ih

end Flat.Dated
