import Flat.Store.Sound
import Flat.Reconcile.Model

namespace Flat.Store
open Reconcile

structure Release where
  owner : Nat
  chain : Nat
  prior : Plan
  group : Nat
  id : Nat
  expected : Head
  next : Plan
deriving DecidableEq

def packConsent (h : Hash) (c : Consent) : Release :=
  ⟨c.owner, c.chain, c.prior, c.group, c.id, compress h c.expected, c.next⟩

structure Facts where
  signed : Key → Role → Release → Bool
  ordinary : Plan → Flat.Store.Rules

def interpretFacts (h : Hash) (w : Facts) : Reconcile.Rules :=
  ⟨fun k role c => w.signed k role (packConsent h c), fun d => interpret h (w.ordinary d)⟩

structure Identity where
  era : Plan
  table : Table

def ready (w : Facts) (o chain : Nat) (s : Identity) (c : Release) : Bool :=
  match read s.table c.group c.id with
  | none => false
  | some (a, _) =>
    decide (c.owner = o ∧ c.chain = chain ∧ c.prior = s.era ∧
      c.expected = s.table.head c.group ∧ s.era.height < c.next.height ∧ a.key ≠ c.next.key) &&
    a.rights.canRelease && w.signed a.key .release c && w.signed c.next.key .accept c

def reset (h : Hash) (w : Facts) (o chain : Nat) (s : Identity) (c : Release) :
    Option Identity :=
  if ready w o chain s c then
    some ⟨c.next, start h c.next.group c.next.id c.next.verifier c.next.pk⟩
  else none

variable {h : Hash} {s : Table} {b : Local.Book} {w : Facts} {o chain : Nat}
  {d : Plan} {c : Consent}

theorem same_reset_check (rep : Represents h b s)
    (nc : Distinct h c.expected (b c.group)) :
    ready w o chain ⟨d,s⟩ (packConsent h c) =
      Reconcile.ready (interpretFacts h w) o chain ⟨d,b⟩ c := by
  have iff : compress h c.expected = compress h (b c.group) ↔ c.expected = b c.group :=
    ⟨nc, congrArg (compress h)⟩
  cases hi : (b c.group).get c.id <;>
    simp [ready, Reconcile.ready, packConsent, rep.lookup, row, hi, rep.header, iff, interpretFacts]

theorem same_reset (rep : Represents h b s)
    (nc : Distinct h c.expected (b c.group)) :
    Option.Rel (fun t u => t.era = u.era ∧ Represents h u.book t.table)
      (reset h w o chain ⟨d,s⟩ (packConsent h c))
      (Reconcile.reset (interpretFacts h w) o chain ⟨d,b⟩ c) := by
  unfold reset Reconcile.reset
  rw [same_reset_check rep nc]
  split
  · exact .some ⟨rfl, initial ..⟩
  · exact .none

end Flat.Store
