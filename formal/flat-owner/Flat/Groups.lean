import Flat.Authority

/-! Direction B. Tags name revocation groups. Every credential change still
passes the flat model. A group retirement is a separate signed operation,
independent of the edit sequence. `clear` specifies the logical view of the
table, not a proposal to loop over storage. -/
namespace Flat.Groups

structure Book where
  rows : State
  tag : Nat → Nat
  epoch : Nat → Nat

def start (manager verifier pk group : Nat) : Book :=
  ⟨init manager verifier pk, fun _ => group, fun _ => 0⟩

structure Version where
  group : Nat
  epoch : Nat
deriving DecidableEq

structure Edit where
  version : Version
  number : Nat
  call : Call

structure Cut where
  version : Version
  actor : Nat
  actorGen : Nat
  sig : Sig

/-- Domain separation is an interface assumption. An edit, acceptance,
or approval is checked in the named group and epoch. A cut signs the owner,
actor and registration, target group and old epoch. No chain ID on edits
or cuts. Payments and messages still bind the chain via Query.account. -/
structure Rules where
  domain : Version → World
  retire : Key → (owner actor generation : Nat) → Version → Sig → Bool

def current (b : Book) (v : Version) := b.epoch v.group = v.epoch
instance (b : Book) (v : Version) : Decidable (current b v) := by unfold current; infer_instance

def edit (w : Rules) (o : Nat) (b : Book) (p : Edit) : Option Book :=
  let op := p.call.op
  let g := p.version.group
  match b.rows.atId op.actor with
  | none => none
  | some a =>
    if current b p.version ∧ p.number = b.rows.counter + 1 ∧
       (a.cred.rights.manage = true ∨ b.tag op.actor = g) ∧
       (op.before = none ∨ b.tag op.target = g) then
      (step (w.domain p.version) o true b.rows p.call).map fun rows =>
        ⟨rows, fun i => if i = op.target then g else b.tag i, b.epoch⟩
    else none

def clear (b : Book) (g : Nat) : Book :=
  ⟨⟨b.rows.counter, fun i => if b.tag i = g then none else b.rows.atId i⟩,
   b.tag, fun j => if j = g then b.epoch j + 1 else b.epoch j⟩

def ready (w : Rules) (o : Nat) (b : Book) (c : Cut) : Bool :=
  match b.rows.atId c.actor with
  | none => false
  | some a =>
    decide (current b c.version ∧ b.tag c.actor ≠ c.version.group ∧ a.gen = c.actorGen) &&
    a.cred.rights.manage && w.retire a.cred.key o c.actor c.actorGen c.version c.sig

def cut (w : Rules) (o : Nat) (b : Book) (c : Cut) : Option Book :=
  if ready w o b c then some (clear b c.version.group) else none

def accepts (w : Rules) (o chain : Nat) (b : Book) (v : Version) (q : Query) : Bool :=
  decide (q.account.chain = chain ∧ current b v ∧ b.tag q.id = v.group) &&
  counts (w.domain v) o b.rows q

inductive Run (w : Rules) (o : Nat) : Book → Book → Prop where
  | refl (b : Book) : Run w o b b
  | change {b t u : Book} (p : Edit) : Run w o b t → edit w o t p = some u → Run w o b u
  | retire {b t u : Book} (c : Cut) : Run w o b t → cut w o t c = some u → Run w o b u

variable {b t u : Book} {c : Cut} {p : Edit} {o chain : Nat} {w : Rules}

theorem edit_ok (h : edit w o b p = some t) :
    current b p.version ∧ t.epoch = b.epoch ∧
    step (w.domain p.version) o true b.rows p.call = some t.rows ∧
    t.tag p.call.op.target = p.version.group ∧
    (Limited b.rows p.call → b.tag p.call.op.actor = p.version.group) := by
  simp only [edit] at h
  split at h
  · contradiction
  · rename_i a ha
    split at h
    · rename_i ok
      cases hs : step (w.domain p.version) o true b.rows p.call <;> simp [hs] at h
      subst t
      refine ⟨ok.1, rfl, rfl, by simp, ?_⟩
      rintro ⟨x, hx, hm⟩
      rw [ha] at hx
      cases Option.some.inj hx
      exact ok.2.2.1.resolve_left (by simp [hm])
    · contradiction

theorem confined (h : edit w o b p = some t) (hl : Limited b.rows p.call) :
    t.tag p.call.op.target = b.tag p.call.op.actor := by
  obtain ⟨_, _, _, ht, ha⟩ := edit_ok h
  exact ht.trans (ha hl).symm

theorem cut_ok (h : cut w o b c = some t) :
    current b c.version ∧ t = clear b c.version.group ∧
    ∃ a, b.rows.atId c.actor = some a ∧ b.tag c.actor ≠ c.version.group ∧
      a.gen = c.actorGen ∧ a.cred.rights.manage = true ∧
      w.retire a.cred.key o c.actor c.actorGen c.version c.sig = true := by
  unfold cut at h
  split at h
  · rename_i ok
    cases ha : b.rows.atId c.actor <;> simp [ready, ha] at ok
    exact ⟨ok.1.1.1, (Option.some.inj h).symm, _, rfl, ok.1.1.2.1, ok.1.1.2.2, ok.1.2, ok.2⟩
  · contradiction

theorem invariant (hs : Inv b.rows) (h : Run w o b t) : Inv t.rows := by
  induction h with
  | refl => exact hs
  | change _ _ he ih => exact preserve ih (edit_ok he).2.2.1
  | retire c _ hc ih =>
    obtain ⟨_, rfl, a, ha, hn, _, hm, _⟩ := cut_ok hc
    constructor
    · exact ⟨c.actor, a, by simp [clear, hn, ha], hm⟩
    · intro i e he
      simp only [clear] at he
      split at he
      · contradiction
      · exact ih.bound i e he
    · intro i e he
      simp only [clear] at he
      split at he
      · contradiction
      · exact ih.valid i e he

theorem monotone (h : Run w o b t) (g : Nat) : b.epoch g ≤ t.epoch g := by
  induction h with
  | refl => exact Nat.le_refl _
  | change _ _ he ih => rw [(edit_ok he).2.1]; exact ih
  | retire _ _ hc ih =>
    rw [(cut_ok hc).2.1]
    simp only [clear]
    split <;> omega

theorem retired (h : cut w o b c = some t) (future : Run w o t u) :
    ¬ current u c.version := by
  have hn := monotone future c.version.group
  obtain ⟨hv, ht, _⟩ := cut_ok h
  simp only [ht, clear, ↓reduceIte] at hn
  unfold current at *
  omega

/-- Includes an outstanding signature from a backup, even after reusing
the same credential index. It is the old version that is refused. -/
theorem old_approval (h : cut w o b c = some t) (future : Run w o t u) (q : Query) :
    accepts w o chain u c.version q = false := by
  simp [accepts, retired h future]

theorem stale_edit (h : cut w o b c = some t) (future : Run w o t u)
    (hv : p.version = c.version) : edit w o u p = none := by
  cases he : edit w o u p with
  | none => rfl
  | some _ => exact False.elim (retired h future (hv ▸ (edit_ok he).1))

theorem stale_cut (h : cut w o b c = some t) (future : Run w o t u) :
    cut w o u c = none := by
  cases hc : cut w o u c with
  | none => rfl
  | some _ => exact False.elim (retired h future (cut_ok hc).1)

theorem other_group {v : Version} (h : cut w o b c = some t)
    (hn : v.group ≠ c.version.group) (q : Query) :
    accepts w o chain t v q = accepts w o chain b v q := by
  rw [(cut_ok h).2.1]
  by_cases hq : b.tag q.id = v.group
  · simp [accepts, current, clear, counts, hn, hq]
  · simp [accepts, current, clear, hq]

/-- Same signed cut on a second network. Other rows and edit counters
may differ. Authority and version must still agree. -/
theorem deliver_elsewhere (h : cut w o b c = some t)
    (ha : u.rows.atId c.actor = b.rows.atId c.actor)
    (hg : u.tag c.actor = b.tag c.actor)
    (hv : u.epoch c.version.group = b.epoch c.version.group) :
    cut w o u c = some (clear u c.version.group) := by
  obtain ⟨hc, _, a, he, hn, hgen, hm, hs⟩ := cut_ok h
  have here : current u c.version := hv.trans hc
  simp [cut, ready, ha, he, here, hg, hn, hgen, hm, hs]

end Flat.Groups
