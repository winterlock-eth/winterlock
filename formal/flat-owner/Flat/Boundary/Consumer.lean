import Flat.Boundary.Owner

/-! Policy evaluation is on the consumer side. The consumer obtains
facts from its chosen owner in the same call. It does not accept a report,
policy, or claimed nonce discipline from the transaction submitter. -/
namespace Flat.Boundary
open Agile Policy

/-- The selected protocol adapter must establish this capability. Merely
finding a nonce in the submitted bytes does not establish it. -/
inductive Protocol where
  | sequential
  | unestablished
deriving DecidableEq

def compatible (p : Protocol) : Scheme → Bool
  | .reusable _ => true
  | .oneTime _ => p == .sequential

def evaluate (h : Hash) (pol : Policies) (p : Protocol) (xs : Path) (f : Facts) : Bool :=
  compatible p f.profile && (pol f.account).any fun filter =>
    filter.allow (f.use,f.profile) && evidence h filter f.history xs

def consume (h : Hash) (pol : Policies) (p : Protocol) (e : Env) (d : Domain)
    (s : Machine) (m : Demand) (a : Approval) (xs : Path) :=
  (inspect e d s m a).any (evaluate h pol p xs)

/-- Unsigned policy preview for a known credential. No owner approval,
fee estimate, successful contract execution or reserved leaf is implied. -/
def preview (h : Hash) (pol : Policies) (p : Protocol) (d : Domain)
    (s : Machine) (m : Demand) (a : Approval) (xs : Path) :=
  (describe d s m a).any (evaluate h pol p xs)

variable {e : Env} {d : Domain} {s : Machine} {m : Demand} {a : Approval}
  {h : Hash} {pol : Policies} {p : Protocol} {xs : Path}

theorem split (h : Hash) (pol : Policies) (p : Protocol) (e : Env) (d : Domain)
    (s : Machine) (m : Demand) (a : Approval) (xs : Path) :
    consume h pol p e d s m a xs =
      (base e d s.state m a && preview h pol p d s m a xs) := by
  cases hb : base e d s.state m a <;> simp [consume,inspect,hb,preview]

/-- At the same snapshot with compatible nonce handling, the external
consumer gives exactly the old integrated verdict for every policy. -/
theorem equivalent (h : Hash) (pol : Policies) (e : Env) (d : Domain)
    (s : Machine) (m : Demand) (a : Approval) (xs : Path) :
    consume h pol .sequential e d s m a xs = vote h pol e d s m a xs := by
  rw [split]
  cases hr : row s.state ⟨a.group,a.q.id⟩ with
  | none => simp [vote,approve,preview,describe,hr]
  | some pair =>
    rcases pair with ⟨k,stamp⟩
    cases hk : k.key <;> cases hf : pol m.account <;>
      simp [vote,approve,preview,describe,evaluate,hf,hr,hk,scheme,compatible,Bool.and_assoc]

theorem requires_report (yes : consume h pol p e d s m a xs = true) :
    ∃ f, inspect e d s m a = some f ∧ compatible p f.profile = true ∧
      ∃ filter, pol m.account = some filter ∧ filter.allow (f.use,f.profile) = true ∧
      evidence h filter f.history xs = true := by
  cases hf : inspect e d s m a with
  | none => simp [consume,hf] at yes
  | some f =>
    have name := (identifies hf).2.1
    cases ht : pol m.account with
    | none => simp [consume,hf,evaluate,name,ht] at yes
    | some filter =>
      simp only [consume,hf,Option.any_some,evaluate,name,ht,Bool.and_eq_true] at yes
      exact ⟨f,rfl,yes.1,filter,rfl,yes.2⟩

theorem narrows (yes : consume h pol p e d s m a xs = true) :
    vote h pol e d s m a xs = true := by
  obtain ⟨f,hf,_,filter,hp,ha,he⟩ := requires_report yes
  have name := (identifies hf).2.1
  rw [← equivalent]
  cases hs : f.profile <;> simp [consume,hf,evaluate,name,hp,compatible,hs,he,hs ▸ ha]

theorem needs_protocol {v : Nat} {f : Facts}
    (seen : inspect e d s m a = some f) (one : f.profile = .oneTime v)
    (yes : consume h pol p e d s m a xs = true) :
    p = .sequential ∧ ∃ n, m.nonce = some n := by
  obtain ⟨g,hg,hc,_⟩ := requires_report yes
  rw [seen] at hg
  cases Option.some.inj hg
  simp [one,compatible] at hc
  refine ⟨hc,?_⟩
  cases hn : m.nonce with
  | none => exact False.elim (message_never_one_time seen hn v one)
  | some n => exact ⟨n,rfl⟩

theorem preview_ignores_signature (h : Hash) (pol : Policies) (p : Protocol)
    (d : Domain) (s : Machine) (m : Demand) (a : Approval) (xs : Path) (bytes : Sig) :
    preview h pol p d s m { a with q := {a.q with sig := bytes} } xs =
    preview h pol p d s m a xs := rfl

theorem strict {plan : Reconcile.Plan} {filter : Filter} {cap : Nat}
    (run : Reach h d plan s) (yes : consume h pol p e d s m a xs = true)
    (hf : pol m.account = some filter) (mode : filter.mode = .history cap)
    (bindingHash : ∀ real, s.state.ledger.paths a.group a.q.id = some real →
      root h real = root h xs → real = xs) :
    s.state.ledger.paths a.group a.q.id = some xs ∧ xs.length ≤ cap ∧
    ∀ fact ∈ xs, filter.allow fact = true := by
  obtain ⟨prior,short,permitted,_⟩ := strict_vote run (narrows yes) hf mode bindingHash
  exact ⟨prior,short,permitted⟩

end Flat.Boundary
