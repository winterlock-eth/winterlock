import Flat.Policy.Props

/-! For one fixed account and fixed policy the observer can retain a single
bit per credential. The underlying owner state and its histories are separate.
A new policy needs replay or a newly trusted starting point. -/
namespace Flat.Policy.Compact

abbrev Bits := Nat → Nat → Bool

def compliant (test : Fact → Bool) (xs : Option Path) : Bool :=
  xs.any fun path => path.all test

def summarize (test : Fact → Bool) (paths : Paths) : Bits :=
  fun g i => compliant test (paths g i)

def install (plan : Reconcile.Plan) (ok : Bool) : Bits :=
  fun g i => decide (g = plan.group ∧ i = plan.id) && ok

def inheritBit (test : Fact → Bool) (s : Recovery.State) (bits : Bits)
    (g i : Nat) (role : Use) (extra : Path) : Bool :=
  match (s.base.book g).get i with
  | none => false
  | some (k, _) => test (role, scheme k.key) && extra.all test && bits g i

def revise (test : Fact → Bool) (s : Recovery.State) (bits : Bits) (r : Local.Request) : Bits :=
  fun g i =>
    if g ≠ r.target then bits g i
    else match r.op with
      | .retire _ => false
      | .set _ row next =>
        if i ≠ row then bits g i
        else next.any fun k => inheritBit test s bits r.source r.actor .grant (possession k)

def approve (policy : Policy) (w : Reconcile.Rules) (o : Nat) (account : Account)
    (s : Recovery.State) (bits : Bits) (era : Reconcile.Plan) (g : Nat)
    (stamp : Local.Group) (q : Query) : Bool :=
  match (s.base.book g).get q.id with
  | none => false
  | some (k, _) =>
    decide (q.account = account) &&
    Reconcile.accepts w o account.chain s.base era g stamp q &&
    policy account (purpose q.purpose, scheme k.key) && bits g q.id

variable (test : Fact → Bool) (s : Ledger)

theorem one (p : Reconcile.Plan) (xs : Option Path) :
    summarize test (singleton p xs) = install p (compliant test xs) := by
  funext g i
  by_cases h : g = p.group ∧ i = p.id
  · simp [summarize, singleton, install, h]
  · simp only [summarize, singleton, install, h, ↓reduceIte, decide_false, Bool.false_and]
    rfl

theorem inherited (g i : Nat) (role : Use) (extra : Path) :
    compliant test (extend s g i role extra) =
      inheritBit test s.current (summarize test s.paths) g i role extra := by
  cases h : (s.current.base.book g).get i <;> cases hp : s.paths g i <;>
    simp [compliant, extend, inheritBit, summarize, h, hp, Bool.and_assoc]

theorem ordinary (r : Local.Request) :
    summarize test (revised s r) = revise test s.current (summarize test s.paths) r := by
  funext g i
  by_cases hg : g ≠ r.target
  · simp [revise, summarize, revised, hg]
  cases hop : r.op with
  | retire _ => simp [summarize, revised, revise, hg, hop, compliant]
  | set _ j next =>
    by_cases hi : i ≠ j
    · simp [revise, summarize, revised, hg, hop, hi]
    cases next with
    | none => simp [summarize, revised, revise, hg, hop, hi, compliant]
    | some k =>
      simp only [summarize, revised, revise, hg, hop, hi, ↓reduceIte, Option.bind_some, Option.any_some]
      exact inherited test s r.source r.actor .grant (possession k)

/-- Both forms of reset use this rule with their respective signature roles. -/
theorem replacement (plan : Reconcile.Plan) (g i : Nat) (role : Use) (extra : Path) :
    summarize test (singleton plan (extend s g i role extra)) =
      install plan (inheritBit test s.current (summarize test s.paths) g i role extra) := by
  rw [one, inherited]

theorem same_decision (policy : Policy) (w : Reconcile.Rules) (o : Nat) (account : Account)
    (era : Reconcile.Plan) (g : Nat) (stamp : Local.Group) (q : Query) :
    accepts policy w o account s era g stamp q =
      approve policy w o account s.current (summarize (policy account) s.paths) era g stamp q := by
  cases h : (s.current.base.book g).get q.id <;> cases hp : s.paths g q.id <;>
    simp [accepts, approve, summarize, compliant, h, hp]

end Flat.Policy.Compact
