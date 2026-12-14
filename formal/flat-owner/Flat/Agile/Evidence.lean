import Flat.Agile.Safety
import Flat.Store.Model

/-! Each row stores a single commitment to the facts of its authorization
path. A policy can change without rewriting that row. The length bound
only applies to relying parties that require historical evidence. -/
namespace Flat.Agile
open Policy

structure Hash where
  empty : Store.Digest
  push : Fact → Store.Digest → Store.Digest

def root (h : Hash) (xs : Path) := xs.foldr h.push h.empty
abbrev Roots := Nat → Nat → Option Store.Digest
def roots (h : Hash) (s : State) : Roots :=
  fun g i => (s.ledger.paths g i).map (root h)

def extendRoot (h : Hash) (s : State) (db : Roots) (g i : Nat)
    (role : Use) (extra : Path) : Option Store.Digest := do
  let (k,_) ← (s.ledger.current.base.book g).get i
  let prior ← db g i
  return h.push (role, scheme k.key) (extra.foldr h.push prior)

def singleRoot (plan : Reconcile.Plan) (x : Option Store.Digest) : Roots :=
  fun g i => if g = plan.group ∧ i = plan.id then x else none

/-- All lookups, including a self-rotation, read the old snapshot first.
Retirement and reset hide obsolete rows with their group and era tags. -/
def updateRoots (h : Hash) (s : State) (db : Roots) : Action → Roots
  | .configure _ _ => db
  | .reset c _ _ => singleRoot c.next
      (extendRoot h s db c.group c.id .release [(.acceptance,scheme c.next.key)])
  | .edit _ p => fun g i =>
    if g ≠ p.req.target then db g i else
    match p.req.op with
    | .retire _ => none
    | .set _ j after =>
      if i ≠ j then db g i else
      after.bind fun k => extendRoot h s db p.req.source p.req.actor .grant (Policy.possession k)

variable {s t : State} {e : Env} {d : Domain} {act : Action} {r : Row}
  {a : Approval} {m : Demand} {h : Hash}

theorem init_roots (h : Hash) (p : Reconcile.Plan) :
    roots h (initial p) = singleRoot p (some (h.push (.bootstrap,scheme p.key) h.empty)) := by
  funext g i
  simp only [roots,initial,beginAt,Policy.singleton,singleRoot]
  split <;> rfl

theorem extended_root (h : Hash) (s : State) (g i : Nat) (role : Use) (extra : Path) :
    (extend s.ledger g i role extra).map (root h) =
      extendRoot h s (roots h s) g i role extra := by
  cases hr : (s.ledger.current.base.book g).get i <;>
    cases hx : s.ledger.paths g i <;>
    simp [extend,extendRoot,roots,hr,hx,root,List.foldr_append]

theorem roots_step (h : Hash) (ok : step e d s act r = some t) :
    roots h t = updateRoots h s (roots h s) act := by
  cases act with
  | configure _ _ =>
    funext g i
    simp [roots,updateRoots,(configured ok).1]
  | reset c x y =>
    obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp (replaced ok).2
    funext g i
    unfold roots
    rw [← he]
    simp only [updateRoots,Policy.singleton,singleRoot]
    split
    · exact extended_root ..
    · rfl
  | edit era p =>
    obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp (edited ok).2.2
    funext g i
    unfold roots
    rw [← he]
    simp only [updateRoots,revised]
    by_cases hg : g ≠ p.req.target
    · simp [hg]
    cases hop : p.req.op with
    | retire _ => simp [hg]
    | set _ j after =>
      by_cases hi : i ≠ j
      · simp [hg,hi]
      cases after with
      | none => simp [hg,hi]
      | some k =>
        simp only [hg,hi,↓reduceIte,Option.bind_some]
        exact extended_root ..

/-- The policy comes from the authenticated account, never the envelope.
'current' checks only the signature used now. 'history' additionally
requires a full opening, capped before decoding by the implementation. -/
inductive Mode where
  | current
  | history (limit : Nat)

structure Filter where
  mode : Mode
  allow : Fact → Bool

abbrev Policies := Account → Option Filter

def evidence (h : Hash) (f : Filter) (stored : Option Store.Digest) (xs : Path) :=
  match f.mode with
  | .current => xs.isEmpty
  | .history cap => decide (xs.length ≤ cap ∧ stored = some (root h xs)) && xs.all f.allow

def approve (h : Hash) (policies : Policies) (e : Env) (d : Domain)
    (s : State) (db : Roots) (m : Demand) (a : Approval) (xs : Path) : Bool :=
  match policies m.account, row s ⟨a.group,a.q.id⟩ with
  | some f, some (k,_) =>
    base e d s m a && f.allow (purpose a.q.purpose, scheme k.key) &&
    evidence h f (db a.group a.q.id) xs
  | _, _ => false

variable {pol : Policies} {db : Roots} {xs : Path}

theorem narrows (yes : approve h pol e d s db m a xs = true) :
    base e d s m a = true ∧
    ∃ f k stamp, pol m.account = some f ∧ row s ⟨a.group,a.q.id⟩ = some (k,stamp) ∧
      f.allow (purpose a.q.purpose,scheme k.key) = true ∧
      evidence h f (db a.group a.q.id) xs = true := by
  unfold approve at yes
  split at yes
  · rename_i f k stamp hf hr
    simp only [Bool.and_eq_true] at yes
    exact ⟨yes.1.1,f,k,stamp,hf,hr,yes.1.2,yes.2⟩
  · contradiction

theorem binding (yes : base e d s m a = true) :
    m.account.chain = d.chain ∧ a.q.account = m.account ∧
    nonceOf a.q.purpose = m.nonce ∧ a.q.hash = m.hash ∧
    a.era = s.ledger.current.base.era := by
  simp only [base,matchesDemand,Reconcile.accepts,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨yes.1.1,yes.1.2.1,yes.1.2.2.1,yes.1.2.2.2,yes.2.1⟩

theorem uses_active {k : Credential} {stamp : Local.Group}
    (yes : base e d s m a = true) (hr : row s ⟨a.group,a.q.id⟩ = some (k,stamp)) :
    stamp = a.stamp ∧ permits k.rights a.q = true ∧ active e s.catalog (scheme k.key) = true := by
  change (s.ledger.current.base.book a.group).get a.q.id = _ at hr
  simp only [base,Reconcile.accepts,Local.accepts,hr,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨_,_,⟨⟨⟨_,same,_⟩,hp⟩,hv⟩⟩ := yes
  refine ⟨same,hp,?_⟩
  cases hk : k.key with
  | reusable _ _ =>
    rw [hk] at hv
    exact (Bool.and_eq_true_iff.mp hv).1
  | wots _ _ _ _ =>
    cases hq : a.q.purpose <;> simp only [hk,check,hq,Bool.and_eq_true] at hv
    · exact (Bool.and_eq_true_iff.mp hv.2).1
    · contradiction

theorem no_retired_vote {k : Credential} {stamp : Local.Group}
    (hr : row s ⟨a.group,a.q.id⟩ = some (k,stamp))
    (dead : s.catalog (scheme k.key) = .retired) :
    approve h pol e d s db m a xs = false := by
  cases hx : approve h pol e d s db m a xs with
  | false => rfl
  | true =>
    have on := (uses_active (narrows hx).1 hr).2.2
    simp [active,dead] at on

/-- Conditional only on the two paths compared. No global injectivity
claim for a fixed-size hash over unbounded histories. -/
theorem faithful {f : Filter} {cap : Nat} {real : Path}
    (yes : approve h pol e d s (roots h s) m a xs = true)
    (hf : pol m.account = some f) (strict : f.mode = .history cap)
    (prior : s.ledger.paths a.group a.q.id = some real)
    (collisionFree : root h real = root h xs → real = xs) :
    real = xs ∧ xs.length ≤ cap ∧ (∀ fact ∈ real, f.allow fact = true) ∧
    accepts (fun _ => f.allow) (rules e d s.catalog) d.owner m.account
      s.ledger a.era a.group a.stamp a.q = true := by
  obtain ⟨hb,f',k,stamp,hf',hr,allowed,proof⟩ := narrows yes
  rw [hf] at hf'
  cases Option.some.inj hf'
  simp only [evidence,strict,roots,prior,Option.map_some,Bool.and_eq_true,decide_eq_true_eq,
    Option.some.injEq] at proof
  obtain rfl := collisionFree proof.1.2
  refine ⟨rfl,proof.1.1,List.all_eq_true.mp proof.2,?_⟩
  obtain ⟨chain,account,_⟩ := binding hb
  change (s.ledger.current.base.book a.group).get a.q.id = _ at hr
  simp only [accepts,hr,prior,account,decide_true,chain,allowed,proof.2,Bool.true_and,Bool.and_true]
  exact (Bool.and_eq_true_iff.mp hb).2

theorem enough {f : Filter} {cap : Nat} {k : Credential} {stamp : Local.Group}
    (hb : base e d s m a = true) (hf : pol m.account = some f) (strict : f.mode = .history cap)
    (hr : row s ⟨a.group,a.q.id⟩ = some (k,stamp))
    (prior : s.ledger.paths a.group a.q.id = some xs)
    (allowed : f.allow (purpose a.q.purpose,scheme k.key) = true)
    (all : xs.all f.allow = true) (short : xs.length ≤ cap) :
    approve h pol e d s (roots h s) m a xs = true := by
  simp [approve,hf,hr,hb,allowed,evidence,strict,roots,prior,all,short]

end Flat.Agile
