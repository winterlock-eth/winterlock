import Flat.Agile.Networks

/-! Composition check. Only the machine carries the policy commitments.
The full authorization lists in its reference state are ghost data. -/
namespace Flat.Agile
open Policy

structure Machine where
  state : State
  db : Roots

def start (h : Hash) (p : Reconcile.Plan) : Machine :=
  ⟨initial p,singleRoot p (some (h.push (.bootstrap,scheme p.key) h.empty))⟩

def commit (h : Hash) (e : Env) (d : Domain) (s : Machine) (act : Action) (r : Row) :=
  (step e d s.state act r).map fun t => Machine.mk t (updateRoots h s.state s.db act)

inductive Reach (h : Hash) (d : Domain) (p : Reconcile.Plan) : Machine → Prop where
  | beginAt : Reach h d p (start h p)
  | next {s t e act r} :
      Reach h d p s → commit h e d s act r = some t → Reach h d p t

/-- This is the only vote entry point. The integration fixes the owner,
chain, registry of account policies and demand. The signer sends a and xs. -/
def vote (h : Hash) (pol : Policies) (e : Env) (d : Domain) (s : Machine)
    (m : Demand) (a : Approval) (xs : Path) :=
  approve h pol e d s.state s.db m a xs

variable {h : Hash} {pol : Policies} {e : Env} {d : Domain} {p : Reconcile.Plan}
  {s : Machine} {m : Demand} {a : Approval} {xs : Path}

theorem consistent (run : Reach h d p s) :
    Run d (initial p) s.state ∧ s.db = roots h s.state := by
  induction run with
  | beginAt => exact ⟨.refl _,(init_roots h p).symm⟩
  | next _ ok ih =>
    obtain ⟨_,hs,rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨.next ih.1 hs,?_⟩
    simp only [ih.2,roots_step h hs]

theorem vote_sound (yes : vote h pol e d s m a xs = true) :
    m.account.chain = d.chain ∧ a.q.account = m.account ∧
    nonceOf a.q.purpose = m.nonce ∧ a.q.hash = m.hash ∧ a.era = s.state.ledger.current.base.era ∧
    ∃ f k, pol m.account = some f ∧
      row s.state ⟨a.group,a.q.id⟩ = some (k,a.stamp) ∧
      permits k.rights a.q = true ∧ active e s.state.catalog (scheme k.key) = true ∧
      f.allow (purpose a.q.purpose,scheme k.key) = true := by
  obtain ⟨hb,f,k,stamp,hf,hr,allowed,_⟩ := narrows yes
  obtain ⟨chain,account,nonce,hash,era⟩ := binding hb
  obtain ⟨rfl,rights,enabled⟩ := uses_active hb hr
  exact ⟨chain,account,nonce,hash,era,f,k,hf,hr,rights,enabled,allowed⟩

/-- No premise that the submitted list is honest or that the caller has
selected the right history entry. Reachability supplies the missing link. -/
theorem strict_vote {f : Filter} {cap : Nat} (run : Reach h d p s)
    (yes : vote h pol e d s m a xs = true) (hf : pol m.account = some f)
    (strict : f.mode = .history cap)
    (bindingHash : ∀ real, s.state.ledger.paths a.group a.q.id = some real →
      root h real = root h xs → real = xs) :
    s.state.ledger.paths a.group a.q.id = some xs ∧ xs.length ≤ cap ∧
    (∀ fact ∈ xs, f.allow fact = true) ∧
    Policy.accepts (fun _ => f.allow) (rules e d s.state.catalog) d.owner m.account
      s.state.ledger a.era a.group a.stamp a.q = true := by
  obtain ⟨history,stored⟩ := consistent run
  obtain ⟨_,_,_,_,_,_,k,_,hr,_⟩ := vote_sound yes
  obtain ⟨real,prior⟩ := known history _ _ k _ hr
  unfold vote at yes
  rw [stored] at yes
  obtain ⟨rfl,ok⟩ := faithful yes hf strict prior (bindingHash real prior)
  exact ⟨prior,ok⟩

theorem leaf_vote {v root start height : Nat} {rights : Rights} (run : Reach h d p s)
    (yes : vote h pol e d s m a xs = true)
    (tree : row s.state ⟨a.group,a.q.id⟩ = some (⟨.wots v root start height,rights⟩,a.stamp)) :
    rights = payment m.account ∧ height > 0 ∧
    ∃ n which, m.nonce = some n ∧ a.q.purpose = .tx n which ∧
      start ≤ n ∧ n - start < 2 ^ (height - 1) ∧
      e.verify (.wots v root start height)
        (.leaf d a.era a.group a.stamp a.q.id a.q.gen m.account
          ((n - start) * 2 + which.val) m.hash) a.q.sig = true := by
  have hb := (narrows yes).1
  obtain ⟨_,account,nonce,hash,_⟩ := binding hb
  have accepted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hb).2).2
  obtain ⟨pay,_,_,ht,n,which,purpose,low,high,check⟩ :=
    Local.one_time_scope (registered (consistent run).1) accepted tree
  rw [purpose] at nonce
  rw [← account,← hash]
  exact ⟨pay,ht,n,which,nonce.symm,purpose,low,high,(Bool.and_eq_true_iff.mp check).2⟩

end Flat.Agile
