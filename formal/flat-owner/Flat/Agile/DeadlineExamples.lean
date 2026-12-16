import Flat.Agile.Deadline
import Flat.Agile.Examples

/-! Executable deadline fixtures on the Agile example owner. A test proof
names the deadline it signs, so a proof made for one deadline fails for any
other. Block times are plain numbers. No cryptography. -/
namespace Flat.Deadline.Examples

open Agile Policy Agile.Examples
open Policy.Migration (genesis first changed empty)

def denv : Deadline.Env where
  digest := Descriptor.codeHash
  observe := fun v => some (observed v)
  signed := fun _ stmt D sig => match stmt with
    | .configure d _ => sig == [1, d.chain, D]
    | .edit d _ _ => sig == [2, d.chain, D]
    | .possession d _ _ => sig == [3, d.chain, D]
    | .reset .release _ => sig == [4, D]
    | .reset .accept _ => sig == [5, D]
    | _ => false
  approve := env.verify

def run (steps : List (Nat × Deadline.Action × Agile.Row)) : Option Agile.State :=
  steps.foldlM (fun s (now, a, r) => Deadline.step denv domain now s a r) setup

/-- A second manager in its own group, so that retiring the first manager's
profile keeps a manager. -/
def backup : Credential := ⟨.reusable 2 500, {manage := true, rotateSelf := true}⟩
def spare : Agile.Row := ⟨5,1⟩
def prepare : List (Nat × Deadline.Action × Agile.Row) :=
  [(5, .configure ⟨genesis,mgr,first,.reusable 2,.enable⟩ ⟨100,[1,1,100]⟩, mgr),
   (6, .edit genesis ⟨0,7,first,5,.set empty 1 (some backup)⟩ ⟨100,[2,1,100]⟩ [3,1,100], mgr)]

/-- Retire the first manager's profile, signed with deadline 20. -/
def retireFirst (claimed : Nat := 20) : Deadline.Action :=
  .configure ⟨genesis,mgr,first,.reusable 1,.retire⟩ ⟨claimed,[1,1,20]⟩

/-- The late landing D17 describes: a retirement that failed for lack of a
surviving manager would land once a backup manager exists. With the
deadline it lands only until its deadline, and a claimed later deadline
breaks the signature. -/
theorem late_retirement :
    (run [(10, retireFirst, mgr)]).isSome = false ∧
    (run (prepare ++ [(18, retireFirst, spare)])).isSome = true ∧
    (run (prepare ++ [(20, retireFirst, spare)])).isSome = true ∧
    (run (prepare ++ [(21, retireFirst, spare)])).isSome = false ∧
    (run (prepare ++ [(21, retireFirst 40, spare)])).isSome = false := by decide

def release (D : Nat) : Signed := ⟨D, [4, D]⟩
def accept (D : Nat) : Signed := ⟨D, [5, D]⟩

/-- A reset against the example owner after the successor's profile 9 is
admitted (plan `next`, consent `consent` from the deadline-free examples). -/
def tryReset (now : Nat) (rel acc : Signed) : Option Bool :=
  (execute (both ++ [config changed (.reusable 9)])).map fun m =>
    (Deadline.step denv domain now m.state (.reset consent rel acc) mgr).isSome

/-- A release prepared long in advance stays usable while the successor's
consent expires soon. An expired acceptance needs a fresh one, not a new
release. Neither half can claim another deadline. -/
theorem separate_deadlines :
    tryReset 50 (release 1000) (accept 60) = some true ∧
    tryReset 50 (release 1000) (accept 40) = some false ∧
    tryReset 50 (release 40) (accept 60) = some false ∧
    tryReset 50 (release 1000) ⟨60, [5, 40]⟩ = some false ∧
    tryReset 50 ⟨1000, [4, 40]⟩ (accept 60) = some false ∧
    tryReset 60 (release 1000) (accept 60) = some true ∧
    tryReset 61 (release 1000) (accept 60) = some false := by decide

/-- Approvals carry no deadline: a payment counts whatever the block time. -/
theorem approvals_undated :
    view both (demand wallet) (pay wallet) [] policies denv.votes = some true := by decide

end Flat.Deadline.Examples
