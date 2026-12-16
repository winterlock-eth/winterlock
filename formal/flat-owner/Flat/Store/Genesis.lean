/-! Computed genesis (D17, contract 05870c16). A member's creation stores one
word, the creation time. Until a write changes them, era 1's plan hash,
group 0's head, row 0 and row 0's dated root are computed from the key in
the member's code (`_genesisMaterial`), with the formulas the previous
creation used to store them.

This file compares two storages of the same contract under the same calls:
`stored`, where creation wrote the genesis state as the previous code did
(with the block time in place of the block number), and the member's
actual storage, read through the genesis branches. Hashes are abstract
functions; nothing here assumes they are injective. The comparison holds
for every sequence of the six storage writes the calls use, from creation
on, given only that a reset raises the era. Profile descriptors are not
compared here (see `Flat.Builtin`). -/
namespace Flat.Genesis

structure Head where
  digest : Nat
  epoch : Nat
  writes : Nat
deriving DecidableEq

/-- `FlatOwner.Key`: profile, material, scope, start, height, rights. -/
structure Key where
  profile : Nat
  material : Nat
  scope : Nat
  start : Nat
  height : Nat
  rights : Nat
deriving DecidableEq

structure Plan where
  era : Nat
  row : Nat
  profile : Nat
  material : Nat
deriving DecidableEq

/-- `FlatOwner._root`: a global manager with MANAGE | ROTATE. -/
def root (p : Plan) : Key := ⟨p.profile, p.material, 0, 0, 0, 3⟩

structure Row where
  key : Key
  stamp : Nat
  era : Nat
  epoch : Nat
deriving DecidableEq

/-- The hashes the owner computes. `context` already includes the domain,
which for one member is a function of the plan hash. -/
structure Hash where
  plan : Plan → Nat
  write : Nat → Nat → Nat → Nat → Key → Nat
  context : Nat → Nat → Head → Nat
  stamp : Nat → Nat → Nat → Nat → Nat
  date : Nat → Nat → Nat → Nat
  bootstrap : Nat → Nat

/-- The owner's storage. `era`, `created` and `rootWritten` share one word
in the contract; `created` and `rootWritten` stay zero in `stored`. -/
structure Storage where
  era : Nat := 0
  created : Nat := 0
  rootWritten : Bool := false
  planHash : Nat := 0
  groups : Nat → Nat → Head := fun _ _ => ⟨0, 0, 0⟩
  rows : Nat → Option Row := fun _ => none
  dated : Nat → Nat := fun _ => 0
  admitted : Nat → Nat := fun _ => 0
  retired : Nat → Bool := fun _ => false

def empty : Storage := {}

/-- A row ID is group (high 64 bits) || local ID. -/
def group (row : Nat) : Nat := row / 2 ^ 64

def set {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

def set2 {α : Type} (f : Nat → Nat → α) (i k : Nat) (v : α) : Nat → Nat → α :=
  fun j l => if j = i ∧ l = k then v else f j l

def advanced (h : Hash) (x : Head) (target : Nat) (k : Key) : Head :=
  ⟨h.write x.digest x.epoch x.writes target k, x.epoch, x.writes + 1⟩

abbrev untouched (x : Head) : Prop := x.writes = 0 ∧ x.epoch = 0

/-- What fixes a member's genesis: the hashes, the genesis profile
(leanSPHINCS-f) and the key read from the member's own code. -/
structure Member where
  hash : Hash
  profile : Nat
  material : Nat

def Member.plan (m : Member) : Plan := ⟨1, 0, m.profile, m.material⟩
def Member.head (m : Member) : Head := advanced m.hash ⟨0, 0, 0⟩ 0 (root m.plan)
def Member.stamp (m : Member) : Nat :=
  m.hash.stamp 0 (m.hash.context (m.hash.plan m.plan) 0 m.head) (m.hash.bootstrap m.profile) 0
def Member.row (m : Member) : Row := ⟨root m.plan, m.stamp, 1, 0⟩

/-! The member's reads (05870c16). -/

def era (s : Storage) : Nat := if s.era = 0 then 1 else s.era

def planHash (m : Member) (s : Storage) : Nat :=
  if s.era = 0 then m.hash.plan m.plan else s.planHash

def headAt (m : Member) (s : Storage) (e g : Nat) : Head :=
  if e = 1 ∧ g = 0 ∧ untouched (s.groups e g) ∧ s.created ≠ 0 then m.head else s.groups e g

def head (m : Member) (s : Storage) (g : Nat) : Head := headAt m s (era s) g

abbrev genesisRow (s : Storage) (row e : Nat) : Prop := row = 0 ∧ e = 1 ∧ s.rootWritten = false

def live (s : Storage) (e row : Nat) (r : Row) : Bool :=
  decide (r.era = e ∧ r.epoch = (s.groups e (group row)).epoch)

/-- `rowAt`: the epoch is compared with the stored head, as in the contract
("the genesis head's epoch is 0, as stored"). -/
def rowAt (m : Member) (s : Storage) (row : Nat) : Option Row :=
  let e := era s
  let r := if genesisRow s row e then (if s.created ≠ 0 then some m.row else none) else s.rows row
  r.filter (live s e row)

def historyRoot (m : Member) (s : Storage) (row : Nat) : Nat :=
  if genesisRow s row (era s) then
    (if s.created = 0 then 0 else m.hash.date 0 m.stamp s.created)
  else s.dated row

def admitted (m : Member) (s : Storage) (id : Nat) : Bool :=
  decide (s.admitted id = era s ∨ (era s = 1 ∧ id = m.profile))

/-! Plain reads of a storage that holds its genesis, as the previous code read it. -/

def storedHead (s : Storage) (g : Nat) : Head := s.groups s.era g

def storedRow (s : Storage) (row : Nat) : Option Row := (s.rows row).filter (live s s.era row)

def storedAdmitted (s : Storage) (id : Nat) : Bool := decide (s.admitted id = s.era)

/-- The storage writes of the four management calls. `oldRoot` and `prior`
are what the call read from its live signer row. -/
inductive Op where
  | install (target : Nat) (k : Key) (oldRoot prior authority acceptance now : Nat)
  | delete (target : Nat) (blank : Key)
  | retire (group : Nat)
  | enable (id : Nat)
  | ban (id : Nat)
  | begin (plan : Plan) (oldRoot prior authority acceptance now : Nat)

/-- `_install`: advance the head as read, store the row and its dated root. -/
def install (m : Member) (s : Storage) (target : Nat) (k : Key)
    (oldRoot prior authority acceptance now : Nat) : Storage :=
  let e := era s
  let x := advanced m.hash (headAt m s e (group target)) target k
  let stamp := m.hash.stamp prior (m.hash.context (planHash m s) target x) authority acceptance
  { s with
    groups := set2 s.groups e (group target) x
    rows := set s.rows target (some ⟨k, stamp, e, x.epoch⟩)
    dated := set s.dated target (m.hash.date oldRoot stamp now)
    rootWritten := s.rootWritten || decide (target = 0) }

def apply (m : Member) (s : Storage) : Op → Storage
  | .install target k r p a c now => install m s target k r p a c now
  | .delete target blank =>
    { s with
      groups := set2 s.groups (era s) (group target)
        (advanced m.hash (headAt m s (era s) (group target)) target blank)
      rows := set s.rows target none
      dated := set s.dated target 0
      rootWritten := s.rootWritten || decide (target = 0) }
  | .retire g => { s with groups := set2 s.groups (era s) g ⟨0, (headAt m s (era s) g).epoch + 1, 0⟩ }
  | .enable id => { s with admitted := set s.admitted id (era s) }
  | .ban id => { s with retired := set s.retired id true }
  | .begin plan r p a c now =>
    let t : Storage :=
      { s with
        era := plan.era
        planHash := m.hash.plan plan
        admitted := set s.admitted plan.profile plan.era }
    install m t plan.row (root plan) r p a c now

def storedInstall (h : Hash) (s : Storage) (target : Nat) (k : Key)
    (oldRoot prior authority acceptance now : Nat) : Storage :=
  let x := advanced h (s.groups s.era (group target)) target k
  let stamp := h.stamp prior (h.context s.planHash target x) authority acceptance
  { s with
    groups := set2 s.groups s.era (group target) x
    rows := set s.rows target (some ⟨k, stamp, s.era, x.epoch⟩)
    dated := set s.dated target (h.date oldRoot stamp now) }

def storedApply (h : Hash) (s : Storage) : Op → Storage
  | .install target k r p a c now => storedInstall h s target k r p a c now
  | .delete target blank =>
    { s with
      groups := set2 s.groups s.era (group target)
        (advanced h (s.groups s.era (group target)) target blank)
      rows := set s.rows target none
      dated := set s.dated target 0 }
  | .retire g => { s with groups := set2 s.groups s.era g ⟨0, (s.groups s.era g).epoch + 1, 0⟩ }
  | .enable id => { s with admitted := set s.admitted id s.era }
  | .ban id => { s with retired := set s.retired id true }
  | .begin plan r p a c now =>
    let t : Storage :=
      { s with
        era := plan.era
        planHash := h.plan plan
        admitted := set s.admitted plan.profile plan.era }
    storedInstall h t plan.row (root plan) r p a c now

/-- The previous creation: `_begin` of era 1's plan with a zero prior. -/
def storedCreation (m : Member) (now : Nat) : Storage :=
  storedApply m.hash empty (.begin m.plan 0 0 (m.hash.bootstrap m.profile) 0 now)

/-- The member's creation: `_created = uint64(block.timestamp)`, nothing else. -/
def creation (now : Nat) : Storage := { empty with created := now % 2 ^ 64 }

/-- The relation between the two storages. -/
structure Rel (m : Member) (o n : Storage) : Prop where
  created : n.created ≠ 0
  era : (n.era = 0 ∧ o.era = 1) ∨ (n.era ≠ 0 ∧ n.era = o.era)
  plan : n.era = 0 → o.planHash = m.hash.plan m.plan
  planStored : n.era ≠ 0 → n.planHash = o.planHash
  groups : ∀ e g, ¬(e = 1 ∧ g = 0) → n.groups e g = o.groups e g
  genesisGroup : untouched (n.groups 1 0) → o.groups 1 0 = m.head
  touchedGroup : ¬untouched (n.groups 1 0) → n.groups 1 0 = o.groups 1 0
  rows : ∀ r, r ≠ 0 → n.rows r = o.rows r
  rowWritten : n.rootWritten = true → n.rows 0 = o.rows 0
  rowGenesis : n.rootWritten = false → n.rows 0 = none ∧ o.rows 0 = some m.row
  dated : ∀ r, r ≠ 0 → n.dated r = o.dated r
  datedWritten : n.rootWritten = true → n.dated 0 = o.dated 0
  datedGenesis : n.rootWritten = false → o.dated 0 = m.hash.date 0 m.stamp n.created
  admitted : ∀ id, id ≠ m.profile → n.admitted id = o.admitted id
  genesisAdmitted : (n.admitted m.profile = 0 ∧ o.admitted m.profile = 1) ∨
    (n.admitted m.profile = o.admitted m.profile ∧ (o.era = 1 → o.admitted m.profile = 1))
  retired : n.retired = o.retired

/-- From creation, any sequence of storage writes in which a reset raises the era. -/
inductive Reach (m : Member) : Storage → Storage → Prop where
  | create (now : Nat) : 0 < now → now < 2 ^ 64 → Reach m (storedCreation m now) (creation now)
  | next {o n : Storage} (op : Op) : Reach m o n →
      (∀ plan r p a c t, op = .begin plan r p a c t → o.era < plan.era) →
      Reach m (storedApply m.hash o op) (apply m n op)

variable {m : Member} {o n : Storage}

theorem era_eq (rel : Rel m o n) : era n = o.era := by
  unfold era
  rcases rel.era with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [ite_eq_left h0]; exact h1.symm
  · rw [ite_eq_right h0]; exact h1

theorem era_pos (rel : Rel m o n) : 1 ≤ o.era := by
  rcases rel.era with ⟨_, h1⟩ | ⟨h0, h1⟩ <;> omega

theorem plan_eq (rel : Rel m o n) : planHash m n = o.planHash := by
  unfold planHash
  by_cases h : n.era = 0
  · rw [ite_eq_left h, rel.plan h]
  · rw [ite_eq_right h, rel.planStored h]

theorem head_eq (rel : Rel m o n) (e g : Nat) : headAt m n e g = o.groups e g := by
  unfold headAt
  by_cases eg : e = 1 ∧ g = 0
  · obtain ⟨rfl, rfl⟩ := eg
    by_cases u : untouched (n.groups 1 0)
    · rw [ite_eq_left ⟨rfl, rfl, u, rel.created⟩, rel.genesisGroup u]
    · rw [ite_eq_right (fun h => u h.2.2.1), rel.touchedGroup u]
  · rw [ite_eq_right (fun h => eg ⟨h.1, h.2.1⟩), rel.groups e g eg]

theorem epoch_eq (rel : Rel m o n) (e g : Nat) : (n.groups e g).epoch = (o.groups e g).epoch := by
  by_cases eg : e = 1 ∧ g = 0
  · obtain ⟨rfl, rfl⟩ := eg
    by_cases u : untouched (n.groups 1 0)
    · rw [rel.genesisGroup u, u.2]; rfl
    · rw [rel.touchedGroup u]
  · rw [rel.groups e g eg]

theorem live_eq (rel : Rel m o n) (e row : Nat) : live n e row = live o e row := by
  funext r
  simp [live, epoch_eq rel]

theorem row_eq (rel : Rel m o n) (row : Nat) : rowAt m n row = storedRow o row := by
  unfold rowAt storedRow
  simp only [era_eq rel, live_eq rel]
  by_cases g : genesisRow n row o.era
  · obtain ⟨rfl, e1, w⟩ := g
    rw [ite_eq_left ⟨rfl, e1, w⟩, ite_eq_left rel.created, (rel.rowGenesis w).2]
  · rw [ite_eq_right g]
    by_cases r0 : row = 0
    · subst r0
      cases w : n.rootWritten
      · have e1 : o.era ≠ 1 := fun e1 => g ⟨rfl, e1, w⟩
        rw [(rel.rowGenesis w).1, (rel.rowGenesis w).2]
        simp [Option.filter, live, Member.row, Ne.symm e1]
      · rw [rel.rowWritten w]
    · rw [rel.rows row r0]

/-- The dated root agrees on every live row (and is only consulted there). -/
theorem root_eq (rel : Rel m o n) {row : Nat} (isLive : (storedRow o row).isSome) :
    historyRoot m n row = o.dated row := by
  unfold historyRoot
  rw [era_eq rel]
  by_cases g : genesisRow n row o.era
  · obtain ⟨rfl, e1, w⟩ := g
    rw [ite_eq_left ⟨rfl, e1, w⟩, ite_eq_right rel.created, rel.datedGenesis w]
  · rw [ite_eq_right g]
    by_cases r0 : row = 0
    · subst r0
      cases w : n.rootWritten
      · have e1 : o.era ≠ 1 := fun e1 => g ⟨rfl, e1, w⟩
        simp [storedRow, (rel.rowGenesis w).2, Option.filter, live, Member.row, Ne.symm e1] at isLive
      · rw [rel.datedWritten w]
    · rw [rel.dated row r0]

theorem admitted_eq (rel : Rel m o n) (id : Nat) : admitted m n id = storedAdmitted o id := by
  unfold admitted storedAdmitted
  rw [era_eq rel]
  by_cases p : id = m.profile
  · subst p
    have := era_pos rel
    rcases rel.genesisAdmitted with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · by_cases e1 : o.era = 1
      · simp [h1, e1]
      · simp [h0, h1, e1]; omega
    · by_cases e1 : o.era = 1 <;> simp [h0, h1, e1]
  · simp [rel.admitted id p, p]

/-- Every read the contract makes agrees with the plain read of the stored genesis. -/
theorem reads (rel : Rel m o n) :
    era n = o.era ∧ planHash m n = o.planHash ∧ (∀ g, head m n g = storedHead o g) ∧
    (∀ row, rowAt m n row = storedRow o row) ∧
    (∀ row, (storedRow o row).isSome → historyRoot m n row = o.dated row) ∧
    (∀ id, admitted m n id = storedAdmitted o id) ∧ n.retired = o.retired := by
  refine ⟨era_eq rel, plan_eq rel, fun g => ?_, row_eq rel, fun _ h => root_eq rel h,
    admitted_eq rel, rel.retired⟩
  simp [head, storedHead, era_eq rel, head_eq rel]

/-- A changed head is never all zero, so a write to group 0 ends its genesis head. -/
theorem group_rel (rel : Rel m o n) (e g : Nat) (x : Head) (changed : ¬untouched x) :
    Rel m { o with groups := set2 o.groups e g x } { n with groups := set2 n.groups e g x } := by
  refine ⟨rel.created, rel.era, rel.plan, rel.planStored, ?_, ?_, ?_, rel.rows, rel.rowWritten,
    rel.rowGenesis, rel.dated, rel.datedWritten, rel.datedGenesis, rel.admitted,
    rel.genesisAdmitted, rel.retired⟩
  · intro e' g' eg
    show set2 n.groups e g x e' g' = set2 o.groups e g x e' g'
    unfold set2
    by_cases hit : e' = e ∧ g' = g
    · rw [ite_eq_left hit, ite_eq_left hit]
    · rw [ite_eq_right hit, ite_eq_right hit]; exact rel.groups e' g' eg
  · intro u
    show set2 o.groups e g x 1 0 = m.head
    change untouched (set2 n.groups e g x 1 0) at u
    unfold set2 at u ⊢
    by_cases hit : 1 = e ∧ 0 = g
    · rw [ite_eq_left hit] at u; exact absurd u changed
    · rw [ite_eq_right hit] at u ⊢; exact rel.genesisGroup u
  · intro u
    show set2 n.groups e g x 1 0 = set2 o.groups e g x 1 0
    change ¬untouched (set2 n.groups e g x 1 0) at u
    unfold set2 at u ⊢
    by_cases hit : 1 = e ∧ 0 = g
    · rw [ite_eq_left hit, ite_eq_left hit]
    · rw [ite_eq_right hit] at u ⊢; rw [ite_eq_right hit]; exact rel.touchedGroup u

/-- Writing or deleting a row stores it in both; row 0 stops being the genesis row. -/
theorem row_rel (rel : Rel m o n) (target : Nat) (v : Option Row) (w : Nat) :
    Rel m { o with rows := set o.rows target v, dated := set o.dated target w }
      { n with
        rows := set n.rows target v
        dated := set n.dated target w
        rootWritten := n.rootWritten || decide (target = 0) } := by
  refine ⟨rel.created, rel.era, rel.plan, rel.planStored, rel.groups, rel.genesisGroup,
    rel.touchedGroup, ?_, ?_, ?_, ?_, ?_, ?_, rel.admitted, rel.genesisAdmitted, rel.retired⟩
  · intro r r0
    show set n.rows target v r = set o.rows target v r
    unfold set
    by_cases t : r = target
    · rw [ite_eq_left t, ite_eq_left t]
    · rw [ite_eq_right t, ite_eq_right t]; exact rel.rows r r0
  · intro written
    show set n.rows target v 0 = set o.rows target v 0
    unfold set
    by_cases t : 0 = target
    · rw [ite_eq_left t, ite_eq_left t]
    · rw [ite_eq_right t, ite_eq_right t]
      apply rel.rowWritten
      have ne : ¬target = 0 := fun h => t h.symm
      simpa [ne] using written
  · intro fresh
    change (n.rootWritten || decide (target = 0)) = false at fresh
    rw [Bool.or_eq_false_iff] at fresh
    have t : ¬(0 = target) := fun h => by simp [← h] at fresh
    show set n.rows target v 0 = none ∧ set o.rows target v 0 = some m.row
    unfold set
    rw [ite_eq_right t, ite_eq_right t]
    exact rel.rowGenesis fresh.1
  · intro r r0
    show set n.dated target w r = set o.dated target w r
    unfold set
    by_cases t : r = target
    · rw [ite_eq_left t, ite_eq_left t]
    · rw [ite_eq_right t, ite_eq_right t]; exact rel.dated r r0
  · intro written
    show set n.dated target w 0 = set o.dated target w 0
    unfold set
    by_cases t : 0 = target
    · rw [ite_eq_left t, ite_eq_left t]
    · rw [ite_eq_right t, ite_eq_right t]
      apply rel.datedWritten
      have ne : ¬target = 0 := fun h => t h.symm
      simpa [ne] using written
  · intro fresh
    change (n.rootWritten || decide (target = 0)) = false at fresh
    rw [Bool.or_eq_false_iff] at fresh
    have t : ¬(0 = target) := fun h => by simp [← h] at fresh
    show set o.dated target w 0 = m.hash.date 0 m.stamp n.created
    unfold set
    rw [ite_eq_right t]
    exact rel.datedGenesis fresh.1

theorem advanced_changed (h : Hash) (x : Head) (target : Nat) (k : Key) :
    ¬untouched (advanced h x target k) := fun u => Nat.succ_ne_zero _ u.1

theorem install_rel (rel : Rel m o n) (target : Nat) (k : Key) (r p a c now : Nat) :
    Rel m (storedInstall m.hash o target k r p a c now) (install m n target k r p a c now) := by
  have hh := head_eq rel (era n) (group target)
  rw [era_eq rel] at hh
  unfold install storedInstall
  simp only [era_eq rel, hh, plan_eq rel]
  exact row_rel (group_rel rel _ _ _ (advanced_changed _ _ _ _)) _ _ _

theorem begin_rel (rel : Rel m o n) (plan : Plan) (up : o.era < plan.era) :
    Rel m
      { o with
        era := plan.era
        planHash := m.hash.plan plan
        admitted := set o.admitted plan.profile plan.era }
      { n with
        era := plan.era
        planHash := m.hash.plan plan
        admitted := set n.admitted plan.profile plan.era } := by
  have pos := era_pos rel
  have big : plan.era ≠ 1 := by omega
  refine ⟨rel.created, Or.inr ⟨by show plan.era ≠ 0; omega, rfl⟩,
    fun h => absurd (show plan.era = 0 from h) (by omega), fun _ => rfl, rel.groups,
    rel.genesisGroup, rel.touchedGroup, rel.rows, rel.rowWritten, rel.rowGenesis, rel.dated,
    rel.datedWritten, rel.datedGenesis, ?_, ?_, rel.retired⟩
  · intro id ne
    show set n.admitted plan.profile plan.era id = set o.admitted plan.profile plan.era id
    unfold set
    by_cases t : id = plan.profile
    · rw [ite_eq_left t, ite_eq_left t]
    · rw [ite_eq_right t, ite_eq_right t]; exact rel.admitted id ne
  · show (set n.admitted plan.profile plan.era m.profile = 0 ∧
        set o.admitted plan.profile plan.era m.profile = 1) ∨
      (set n.admitted plan.profile plan.era m.profile =
        set o.admitted plan.profile plan.era m.profile ∧
        (plan.era = 1 → set o.admitted plan.profile plan.era m.profile = 1))
    unfold set
    by_cases t : m.profile = plan.profile
    · rw [ite_eq_left t, ite_eq_left t]
      exact Or.inr ⟨rfl, fun e1 => absurd e1 big⟩
    · rw [ite_eq_right t, ite_eq_right t]
      rcases rel.genesisAdmitted with h | ⟨h0, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, fun e1 => absurd e1 big⟩

theorem enable_rel (rel : Rel m o n) (id : Nat) :
    Rel m { o with admitted := set o.admitted id o.era }
      { n with admitted := set n.admitted id (era n) } := by
  rw [era_eq rel]
  refine ⟨rel.created, rel.era, rel.plan, rel.planStored, rel.groups, rel.genesisGroup,
    rel.touchedGroup, rel.rows, rel.rowWritten, rel.rowGenesis, rel.dated, rel.datedWritten,
    rel.datedGenesis, ?_, ?_, rel.retired⟩
  · intro x ne
    show set n.admitted id o.era x = set o.admitted id o.era x
    unfold set
    by_cases t : x = id
    · rw [ite_eq_left t, ite_eq_left t]
    · rw [ite_eq_right t, ite_eq_right t]; exact rel.admitted x ne
  · show (set n.admitted id o.era m.profile = 0 ∧ set o.admitted id o.era m.profile = 1) ∨
      (set n.admitted id o.era m.profile = set o.admitted id o.era m.profile ∧
        (o.era = 1 → set o.admitted id o.era m.profile = 1))
    unfold set
    by_cases t : m.profile = id
    · rw [ite_eq_left t, ite_eq_left t]
      exact Or.inr ⟨rfl, fun h => h⟩
    · rw [ite_eq_right t, ite_eq_right t]; exact rel.genesisAdmitted

theorem preserve (rel : Rel m o n) (op : Op)
    (raise : ∀ plan r p a c t, op = .begin plan r p a c t → o.era < plan.era) :
    Rel m (storedApply m.hash o op) (apply m n op) := by
  cases op with
  | install target k r p a c now => exact install_rel rel target k r p a c now
  | begin plan r p a c now =>
    exact install_rel (begin_rel rel plan (raise plan r p a c now rfl)) _ _ _ _ _ _ _
  | delete target blank =>
    have hh := head_eq rel (era n) (group target)
    rw [era_eq rel] at hh
    simp only [apply, storedApply, era_eq rel, hh]
    exact row_rel (group_rel rel _ _ _ (advanced_changed _ _ _ _)) _ _ _
  | retire g =>
    have hh := head_eq rel (era n) g
    rw [era_eq rel] at hh
    simp only [apply, storedApply, era_eq rel, hh]
    exact group_rel rel _ _ _ (fun u => Nat.succ_ne_zero _ u.2)
  | enable id => exact enable_rel rel id
  | ban id =>
    refine ⟨rel.created, rel.era, rel.plan, rel.planStored, rel.groups, rel.genesisGroup,
      rel.touchedGroup, rel.rows, rel.rowWritten, rel.rowGenesis, rel.dated, rel.datedWritten,
      rel.datedGenesis, rel.admitted, rel.genesisAdmitted, ?_⟩
    show set n.retired id true = set o.retired id true
    rw [rel.retired]

theorem initial {now : Nat} (pos : 0 < now) (fits : now < 2 ^ 64) :
    Rel m (storedCreation m now) (creation now) := by
  have mod : now % 2 ^ 64 = now := Nat.mod_eq_of_lt fits
  have g0 : group 0 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show now % 2 ^ 64 ≠ 0
    omega
  · left; exact ⟨rfl, rfl⟩
  · intro _; rfl
  · intro h; exact absurd rfl h
  · intro e g eg
    dsimp only [creation, storedCreation, storedApply, storedInstall, empty]
    unfold set2
    rw [ite_eq_right (fun h => eg ⟨h.1, h.2.trans g0⟩)]
  · intro _
    dsimp only [storedCreation, storedApply, storedInstall, empty]
    unfold set2
    rw [ite_eq_left ⟨rfl, g0.symm⟩]
    rfl
  · intro u; exact absurd ⟨rfl, rfl⟩ u
  · intro r r0
    dsimp only [creation, storedCreation, storedApply, storedInstall, empty]
    unfold set
    rw [ite_eq_right (show ¬r = m.plan.row from r0)]
  · intro w; simp [creation, empty] at w
  · intro _; exact ⟨rfl, rfl⟩
  · intro r r0
    dsimp only [creation, storedCreation, storedApply, storedInstall, empty]
    unfold set
    rw [ite_eq_right (show ¬r = m.plan.row from r0)]
  · intro w; simp [creation, empty] at w
  · intro _
    show set (fun _ => 0) 0 _ 0 = m.hash.date 0 m.stamp (now % 2 ^ 64)
    rw [mod]; rfl
  · intro id ne
    show 0 = set (fun _ => 0) m.profile 1 id
    unfold set
    rw [ite_eq_right ne]
  · left
    refine ⟨rfl, ?_⟩
    show set (fun _ => 0) m.profile 1 m.profile = 1
    unfold set
    rw [ite_eq_left rfl]
  · rfl

theorem related (run : Reach m o n) : Rel m o n := by
  induction run with
  | create now pos fits => exact initial pos fits
  | next op _ raise ih => exact preserve ih op raise

/-- After any sequence of calls from creation, every read of the member
equals the plain read of a storage where creation stored its genesis. -/
theorem computed (run : Reach m o n) :
    era n = o.era ∧ planHash m n = o.planHash ∧ (∀ g, head m n g = storedHead o g) ∧
    (∀ row, rowAt m n row = storedRow o row) ∧
    (∀ row, (storedRow o row).isSome → historyRoot m n row = o.dated row) ∧
    (∀ id, admitted m n id = storedAdmitted o id) ∧ n.retired = o.retired :=
  reads (related run)

/-- At creation the genesis is a function of the key in the member's code
and the creation time: era 1's plan, group 0's head, row 0 and its dated
root, with the genesis profile admitted, exactly as the previous creation stored. -/
theorem genesis {now : Nat} (pos : 0 < now) (fits : now < 2 ^ 64) :
    era (creation now) = 1 ∧ planHash m (creation now) = m.hash.plan m.plan ∧
    head m (creation now) 0 = m.head ∧ rowAt m (creation now) 0 = some m.row ∧
    historyRoot m (creation now) 0 = m.hash.date 0 m.stamp now ∧
    admitted m (creation now) m.profile = true ∧
    planHash m (creation now) = (storedCreation m now).planHash ∧
    (∀ g, head m (creation now) g = storedHead (storedCreation m now) g) ∧
    (∀ row, rowAt m (creation now) row = storedRow (storedCreation m now) row) ∧
    (∀ row, historyRoot m (creation now) row = (storedCreation m now).dated row) := by
  have mod : now % 2 ^ 64 = now := Nat.mod_eq_of_lt fits
  have rel := initial (m := m) pos fits
  have c0 : now ≠ 0 := by omega
  refine ⟨by simp [era, creation, empty], by simp [planHash, creation, empty], ?_, ?_, ?_, ?_,
    plan_eq rel, fun g => (reads rel).2.2.1 g, row_eq rel, fun row => ?_⟩
  · simp [head, headAt, era, creation, empty, untouched, mod, c0]
  · simp [rowAt, era, genesisRow, creation, empty, mod, c0, Option.filter, live, Member.row, group]
  · simp [historyRoot, era, genesisRow, creation, empty, mod, c0]
  · simp [admitted, era, creation, empty]
  · unfold historyRoot
    by_cases g : genesisRow (creation now) row (era (creation now))
    · obtain ⟨rfl, e1, w⟩ := g
      rw [ite_eq_left ⟨rfl, e1, w⟩, ite_eq_right rel.created]
      exact (rel.datedGenesis w).symm
    · rw [ite_eq_right g]
      have r0 : row ≠ 0 := fun r0 => g ⟨r0, by simp [era, creation, empty], rfl⟩
      exact rel.dated row r0

/-- Storage whose creation time is zero, as the shared implementation's own,
has no genesis: no group head is computed and no row is live. -/
theorem no_genesis (row e g : Nat) :
    headAt m empty e g = ⟨0, 0, 0⟩ ∧ rowAt m empty row = none ∧ historyRoot m empty row = 0 := by
  refine ⟨by simp [headAt, empty], ?_, ?_⟩
  · unfold rowAt
    by_cases h : genesisRow empty row (era empty) <;> simp [h, empty]
  · unfold historyRoot
    by_cases h : genesisRow empty row (era empty) <;> simp [h, empty]

/-! The genesis key comes from the member's code. -/

/-- The 45-byte ERC-1167 proxy for a 20-byte implementation address. -/
def proxy (implementation : List Nat) : List Nat :=
  [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73] ++ implementation ++
  [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]

/-- Big-endian word of a byte string. -/
def word (bytes : List Nat) : Nat := bytes.foldl (fun acc b => acc * 256 + b) 0

/-- `FlatSafeOwner._genesisMaterial`: the 32 bytes after the proxy when the
code is exactly 77 bytes long, zero otherwise. -/
def material (code : List Nat) : Nat :=
  if code.length = 77 then word ((code.drop 45).take 32) else 0

theorem proxy_length {implementation : List Nat} (h : implementation.length = 20) :
    (proxy implementation).length = 45 := by
  simp [proxy, h]

/-- A member's code is the proxy followed by its first key; that key is its genesis material. -/
theorem member_material {implementation key : List Nat} (hi : implementation.length = 20)
    (hk : key.length = 32) : material (proxy implementation ++ key) = word key := by
  have hp := proxy_length hi
  have len : (proxy implementation ++ key).length = 77 := by simp [hp, hk]
  simp only [material, len, ↓reduceIte]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
  simp [List.take_of_length_le, hk]

theorem other_code {code : List Nat} (h : code.length ≠ 77) : material code = 0 := by
  simp [material, h]

end Flat.Genesis
