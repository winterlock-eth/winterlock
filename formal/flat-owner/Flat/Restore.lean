import Device.OneTime
import Device.Stateless

/-! Restore experiments with the existing specifications. Each signing
decision uses the same write/read/recheck path. The split into two separate
histories is the extra assumption here. No relayer or outside log consulted. -/
namespace Flat.Restore

abbrev Tree := Device.OneTime.Tree Nat

def snapshot : Tree := ⟨10, 4, []⟩

/-- Only report an index if the signer actually reaches the sign decision. -/
def pay (t : Tree) (digest : Nat) : Option (Tree × Nat) :=
  match Device.OneTime.decide t 10 digest with
  | .sign i => some (t, i)
  | .write r =>
    match Device.OneTime.read t r with
    | .error _ => none
    | .ok next =>
      match Device.OneTime.decide next 10 digest with
      | .sign i => some (next, i)
      | _ => none
  | _ => none

def nextIndex (h : Option (Tree × Nat)) (digest : Nat) : Option Nat :=
  (h.bind fun prev => pay prev.1 digest).map Prod.snd

/-- Two copies of the same tree secret and empty log, or one rollback to
that snapshot. Both choose leaf 0. With a continuous log the second uses 1. -/
theorem copied_leaf :
    (pay snapshot 123).map Prod.snd = some 0 ∧
    (pay snapshot 456).map Prod.snd = some 0 ∧
    nextIndex (pay snapshot 123) 456 = some 1 ∧
    nextIndex (pay snapshot 123) 123 = some 0 := by decide

/-- Even a manager restricted to one distinct digest can exceed that
budget if two copies sign independently. The limit of one is an example,
not a constraint imposed by the contract or a wallet default. -/
def backup : Device.Stateless.Budget Nat := ⟨1, 0, none⟩

def authorize (b : Device.Stateless.Budget Nat) (digest : Nat) :
    Option (Device.Stateless.Budget Nat) :=
  match Device.Stateless.decide b digest with
  | .write d =>
    match Device.Stateless.read b d with
    | .error _ => none
    | .ok next =>
      match Device.Stateless.decide next digest with
      | .sign => some next
      | _ => none
  | .sign => some b
  | .spent => none

theorem copied_manager :
    (authorize backup 101).isSome = true ∧
    (authorize backup 102).isSome = true ∧
    ((authorize backup 101).bind fun b => authorize b 102).isNone = true ∧
    ((authorize backup 101).bind fun b => authorize b 101).isSome = true := by decide

end Flat.Restore
