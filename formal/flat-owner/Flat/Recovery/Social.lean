import Flat.Agile.Lifetime

/-! The ordinary model includes the exclusive RECOVER permission.
Pin adds the optional removal delay experiment.
The interval studied starts after arming and ends at removal or recovery.
A fixed environment for the two recovery checks includes verifier availability.
The intervening managers and environments need not be honest. -/
namespace Flat.Social
open Agile Policy

structure Pin where
  row : Row
  verifier : Nat
  material : Nat
  successor : Nat

def guardian (p : Pin) : Credential := ⟨.reusable p.verifier p.material,recoveryOnly⟩

/-- All live recovery rows in a reachable book have precisely this shape,
including those installed by an arbitrary sequence of managers. -/
theorem exclusive {d : Domain} {s : Agile.State} {era : Reconcile.Plan} {r : Row}
    {k : Credential} {stamp : Local.Group}
    (run : Agile.Run d (Agile.initial era) s) (live : row s r = some (k, stamp))
    (recover : k.rights.recover = true) :
    k.rights = recoveryOnly ∧ ∃ v pk, k.key = .reusable v pk := by
  have valid := registered run r.group r.id k stamp live
  cases key : k.key with
  | reusable v pk =>
    simp [Credential.valid,key,recover] at valid
    exact ⟨valid,v,pk,rfl⟩
  | wots v root start height =>
    cases scope : k.rights.scope <;> simp [Credential.valid,key,scope,Credential.treeFor] at valid
    rw [valid.2] at recover
    contradiction

theorem no_vote (p : Pin) (q : Query) : permits (guardian p).rights q = false := by
  cases h : q.purpose <;> simp [permits,guardian,recoveryOnly,h]

theorem no_edit (p : Pin) (req : Local.Request) :
    Local.permission (guardian p) req = false := by
  simp only [Local.permission,guardian]
  split
  · rfl
  · cases op : req.op with
    | retire => rfl
    | set x i k =>
      simp only [allowed]
      split
      · cases k <;> rfl
      · cases k with
        | none => cases x.get i <;> rfl
        | some a =>
          cases x.get i with
          | some => rfl
          | none => cases scope : a.rights.scope <;> simp [canIssue,scope,recoveryOnly]

variable {p : Pin} {e : Env} {d : Domain} {s t u : Agile.State} {a : Action} {r : Row}

theorem no_survivor {stamp} (live : row t p.row = some (guardian p, stamp)) :
    manager e t p.row = false := by simp [manager,live,guardian,recoveryOnly]

theorem cannot_be_last (ok : Agile.step e d s a r = some t)
    {stamp} (live : row t p.row = some (guardian p, stamp)) : r ≠ p.row := by
  intro eq
  have yes := (applied ok).2
  rw [eq,no_survivor live] at yes
  contradiction

/-- While both profiles are admitted they cannot be enabled again. Neither
can be retired. A reset consumes the pin and is outside this interval. -/
def allowedDuring (p : Pin) : Action → Prop
  | .configure order _ => Scheme.reusable p.verifier ≠ order.target ∧
      Scheme.reusable p.successor ≠ order.target
  | .edit _ packet => p.row.group ≠ packet.req.target
  | .reset .. => False

inductive Interval (p : Pin) (d : Domain) : Agile.State → Agile.State → Prop where
  | start (s : Agile.State) : Interval p d s s
  | next {s t u : Agile.State} {e : Env} {a : Action} {survivor : Row} : Interval p d s t → allowedDuring p a →
      Agile.step e d t a survivor = some u → Interval p d s u

structure Preserved (p : Pin) (s t : Agile.State) : Prop where
  era : t.ledger.current.base.era = s.ledger.current.base.era
  group : t.ledger.current.base.book p.row.group = s.ledger.current.base.book p.row.group
  quorum : t.catalog (.reusable p.verifier) = s.catalog (.reusable p.verifier)
  target : t.catalog (.reusable p.successor) = s.catalog (.reusable p.successor)

theorem one (ok : Agile.step e d s a r = some t) (keep : allowedDuring p a) :
    Preserved p s t := by
  cases a with
  | reset => contradiction
  | configure order sig =>
    obtain ⟨ledger,phases,_⟩ := configured ok
    constructor
    · rw [ledger]
    · rw [ledger]
    · simp [phases,toggle,keep.1]
    · simp [phases,toggle,keep.2]
  | edit era packet =>
    obtain ⟨_,same,ed⟩ := Reconcile.edit_ok (core_edit ok)
    exact ⟨same,Local.unchanged ed keep,by rw [(edited ok).2.1],by rw [(edited ok).2.1]⟩

theorem preserved (run : Interval p d s t) : Preserved p s t := by
  induction run with
  | start => exact ⟨rfl,rfl,rfl,rfl⟩
  | next _ keep ok ih =>
    have step := one ok keep
    exact ⟨step.era.trans ih.era,step.group.trans ih.group,
      step.quorum.trans ih.quorum,step.target.trans ih.target⟩

def consent (d : Domain) (p : Pin) (s : Agile.State) (next : Reconcile.Plan) : Reconcile.Consent :=
  ⟨d.owner,d.chain,s.ledger.current.base.era,p.row.group,p.row.id,
    s.ledger.current.base.book p.row.group,next⟩

/-- Immediate recovery requires no signature by a manager. The two
checkKey premises include both current admissions and both verifications. -/
theorem release {n : Reconcile.Plan} {x y : Sig} {stamp : Local.Group}
    (live : row s p.row = some (guardian p, stamp))
    (higher : s.ledger.current.base.era.height < n.height)
    (fresh : (guardian p).key ≠ n.key)
    (auth : checkKey e s.catalog (guardian p).key (.reset .release (consent d p s n)) x = true)
    (accept : checkKey e s.catalog n.key (.reset .accept (consent d p s n)) y = true) :
    Reconcile.reset (rules e d s.catalog x y) d.owner d.chain s.ledger.current.base
      (consent d p s n) = some (Reconcile.clean n) :=
  Reconcile.install rfl rfl rfl rfl higher live rfl fresh auth accept

def ready (e : Env) (d : Domain) (p : Pin) (s : Agile.State)
    (n : Reconcile.Plan) (release accept : Sig) :=
  let c := consent d p s n
  let k := (guardian p).key
  decide (n.verifier = p.successor ∧ c.prior.height < n.height ∧ k ≠ n.key) &&
    (row s p.row).any (fun pair => pair.1 == guardian p) &&
    checkKey e s.catalog k (.reset .release c) release &&
    checkKey e s.catalog n.key (.reset .accept c) accept

/-- With the same keys, approvals and observations, an intervening sequence
of permitted manager actions cannot invalidate a prepared recovery. -/
theorem ready_iff (run : Interval p d s t) (n : Reconcile.Plan) (x y : Sig) :
    ready e d p t n x y = ready e d p s n x y := by
  have h := preserved run
  apply Bool.eq_iff_iff.mpr
  by_cases eq : n.verifier = p.successor
  · simp [ready,consent,h.era,row,h.group,checkKey,active,guardian,
      scheme,Reconcile.Plan.key,eq,h.quorum,h.target]
    intros
    exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  · simp [ready,eq]

/-- Notice starts on inclusion. An expired window needs a new request.
A second manager authorization is also required in the Solidity variant. -/
def canRemove (start delay window now : Nat) :=
  start + delay ≤ now ∧ now < start + delay + window

theorem before_deadline {start delay window now : Nat} (early : now < start + delay) :
    ¬canRemove start delay window now := fun ok => Nat.not_le_of_lt early ok.1

theorem expired {start delay window now : Nat} (late : start + delay + window ≤ now) :
    ¬canRemove start delay window now := fun ok => Nat.not_le_of_lt ok.2 late

end Flat.Social
