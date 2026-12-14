import Flat.External.Stamp

/-! A ghost map indexed by registration name. Its sole read on installation
is the previous issuer stamp. Old cells are used only by the proof. -/
namespace Flat.Stamp
open External Agile Policy

abbrev Heads := Ref → Store.Digest
abbrev Table := Option Ref → Store.Digest

def item (h : Heads) (l : Link) : Item := ⟨l.child,h l.child,l.facts⟩

def update (mix : Mix) (h : Heads) (db : Table) (l : Link) : Table :=
  fun i => if i = some l.child then mix (db l.parent) (item h l) else db i

def replay (mix : Mix) (h : Heads) (j : Journal) : Table :=
  j.foldr (fun l db => update mix h db l) (fun _ => 0)

def Correct (mix : Mix) (h : Heads) (j : Journal) (db : Table) :=
  db none = 0 ∧ ∀ l ∈ j, db (some l.child) = mix (db l.parent) (item h l)

variable {j : Journal} {p : Reconcile.Plan} {d : Domain} {s t : Agile.State}
  {e : Env} {m : Demand} {a : Approval} {f : Report} {act : Action} {r : Row}
  {l : Link} {h : Heads} {mix : Mix} {db : Table}

def earlier (s : Agile.State) (ref : Option Ref) := ∀ i, ref = some i → past s i

theorem issuing {g i child role extra} (run : History d p s j)
    (event : issue d (erase s) g i child role extra = some l) : earlier s l.parent := by
  obtain ⟨⟨k,stamp⟩,live,eq⟩ := Option.map_eq_some_iff.mp event
  subst l
  obtain ⟨_,_,route⟩ := complete run g i k stamp live
  intro ref he
  cases route with
  | @via parent _ _ member same _ =>
    rw [← Option.some.inj he]
    change past s (name d s.ledger.current.base.era.height g i stamp)
    rw [← same]
    exact (immutable run).2 parent member

theorem parent_before (run : History d p s j)
    (event : emitted d (erase s) act = some l) : earlier s l.parent := by
  cases act with
  | configure => contradiction
  | reset => exact issuing run event
  | edit era packet =>
    cases hop : packet.req.op with
    | retire => simp [emitted,hop] at event
    | set x i key =>
      cases key with
      | none => simp [emitted,hop] at event
      | some k =>
        simp only [emitted,hop] at event
        exact issuing run event

theorem parents (run : History d p s j) : ∀ link ∈ j, earlier s link.parent := by
  induction run with
  | start =>
    intro link mem
    simp at mem
    subst link
    intro i hi
    contradiction
  | @next s t e act r j prior ok ih =>
    intro link mem i hi
    apply past_grows ok
    cases event : emitted d (erase s) act with
    | none => exact ih link (by simpa [record,event] using mem) i hi
    | some new =>
      simp only [record,event,List.mem_cons] at mem
      rcases mem with rfl | old
      · exact parent_before prior event i hi
      · exact ih link old i hi

theorem preserve (run : History d p s j) (ok : Agile.step e d s act r = some t)
    (event : emitted d (erase s) act = some l) (correct : Correct mix h j db) :
    Correct mix h (l :: j) (update mix h db l) := by
  have fresh := (advances ok event).1
  have stable : ∀ i, earlier s i → update mix h db l i = db i := by
    intro i before
    unfold update
    split
    · rename_i eq; exact False.elim (fresh (before _ eq))
    · rfl
  constructor
  · simpa [update] using correct.1
  intro x mem
  rcases List.mem_cons.mp mem with rfl | old
  · rw [stable _ (parent_before run event)]
    simp [update]
  · have prior : earlier s (some x.child) := by
      intro i eq
      rw [← Option.some.inj eq]
      exact (immutable run).2 x old
    rw [stable _ prior,stable _ (parents run x old)]
    exact correct.2 x old

theorem consistent (mix : Mix) (h : Heads) (run : History d p s j) :
    Correct mix h j (replay mix h j) := by
  induction run with
  | start =>
    constructor
    · rfl
    intro x mem
    simp at mem
    subst x
    simp [replay,update,genesis]
  | @next s t e act r j prior ok ih =>
    cases event : emitted d (erase s) act with
    | none => exact ih
    | some new => exact preserve prior ok event ih

theorem stored {ref xs} (correct : Correct mix h j db) (chain : Chain j h ref xs) :
    db ref = digest mix xs := by
  induction chain with
  | start => exact correct.1
  | @next link prior mem _ ih =>
    rw [correct.2 link mem, ih]
    rfl

/-- End-to-end statement for the reference transitions. A false opening
checked against the incrementally maintained live stamp exhibits a binding
failure on the actual and alleged paths, even if the archive is untrusted. -/
theorem checked (mix : Mix) (h : Heads) (run : History d p s j)
    (ok : inspect e d (erase s) m a = some f) :
    ∃ actual, Chain j h (some f.atRow) actual ∧
      replay mix h j (some f.atRow) = digest mix actual ∧
      ∀ given, replay mix h j (some f.atRow) = digest mix given → ¬ Bad mix actual given →
        s.ledger.paths a.group a.q.id = some (facts given) := by
  obtain ⟨actual,c,path⟩ := live h run ok
  have eq := stored (consistent mix h run) c
  exact ⟨actual,c,eq,fun _ matched safe => faithful path (eq.symm.trans matched) safe⟩

end Flat.Stamp
