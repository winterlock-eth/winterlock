import Flat.Agile.Machine

/-! Policy-free owner interface. A report is an authenticated return value
only within the call that produced it. The caller supplies its actual demand.
The verifier profile identifies the class of cryptographic requirements. -/
namespace Flat.Boundary
open Agile Policy

structure Facts where
  domain : Domain
  account : Account
  nonce : Option Nat
  hash : Nat
  use : Use
  profile : Scheme
  history : Option Store.Digest
deriving DecidableEq

/-- A public description, independent of the signature bytes. It makes
no claim about authorization and can be used to preview a policy. -/
def describe (d : Domain) (s : Machine) (m : Demand) (a : Approval) : Option Facts :=
  (row s.state ⟨a.group,a.q.id⟩).map fun (k,_) =>
    ⟨d,m.account,m.nonce,m.hash,purpose a.q.purpose,scheme k.key,s.db a.group a.q.id⟩

/-- Only this read-only operation can supply evidence to the consumer.
No policy, guard address or account-specific allowlist is an input. -/
def inspect (e : Env) (d : Domain) (s : Machine) (m : Demand) (a : Approval) : Option Facts :=
  if base e d s.state m a then describe d s m a else none

variable {e : Env} {d : Domain} {s : Machine} {m : Demand} {a : Approval} {f : Facts}

theorem verified (ok : inspect e d s m a = some f) :
    base e d s.state m a = true ∧ describe d s m a = some f := by
  unfold inspect at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

theorem identifies (ok : inspect e d s m a = some f) :
    f.domain = d ∧ f.account = m.account ∧ f.nonce = m.nonce ∧ f.hash = m.hash ∧
    f.use = purpose a.q.purpose ∧ f.history = s.db a.group a.q.id ∧
    ∃ k, row s.state ⟨a.group,a.q.id⟩ = some (k,a.stamp) ∧ f.profile = scheme k.key ∧
      permits k.rights a.q = true ∧ active e s.state.catalog f.profile = true := by
  obtain ⟨hb,hd⟩ := verified ok
  obtain ⟨⟨k,stamp⟩,hr,rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨rfl,hp,ha⟩ := uses_active hb hr
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,k,hr,rfl,hp,ha⟩

theorem message_never_one_time (ok : inspect e d s m a = some f)
    (msg : m.nonce = none) (v : Nat) : f.profile ≠ .oneTime v := by
  have hb := (verified ok).1
  have hn := (binding hb).2.2.1.trans msg
  obtain ⟨_,_,_,_,_,_,k,hr,profile,_⟩ := identifies ok
  intro one
  have eq := profile.symm.trans one
  change (s.state.ledger.current.base.book a.group).get a.q.id = _ at hr
  cases hq : a.q.purpose <;> simp [hq,nonceOf] at hn
  cases hk : k.key <;> simp [hk,scheme] at eq
  simp [base,Reconcile.accepts,Local.accepts,hr,check,hk,hq] at hb

/-- A boolean observer of a policy-independent output cannot implement
two disagreeing policies without a consumer that knows which applies. -/
theorem distinguish (blind : Facts → Bool) (x : Facts) (allow deny : Facts → Bool)
    (yes : allow x = true) (no : deny x = false) :
    ¬ (blind x = allow x ∧ blind x = deny x) := by
  simp [yes,no]

end Flat.Boundary
