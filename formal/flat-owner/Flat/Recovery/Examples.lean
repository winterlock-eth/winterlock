import Flat.Recovery.Veto
import Flat.Reconcile.Examples

/-! Local timestamp units here are arbitrary. A height-1 successor and a
five-unit window are examples, not deployment choices. -/
namespace Flat.Recovery.Examples
open Reconcile.Examples (origin successor different)

def base := Reconcile.clean origin
def home := idle base

def backup (n : Nat) : Ticket :=
  ⟨99, n, origin, 0, 7, base.book 0, successor, 4⟩

def evidence (n : Nat) : Evidence := fun key role r =>
  [(origin.key, Role.grant, backup n), (successor.key, Role.claim, backup n)].contains (key, role, r)

def submitted (n atTime : Nat) := start (evidence n) 99 n atTime home (backup n)
def complete (s : Option State) (n atTime : Nat) := s.bind fun x => finish 99 n atTime x
def plan (s : Option State) := s.map fun x => x.base.era

def veto := Reconcile.Examples.rotate 200
def rotation := Reconcile.Examples.rules []
def cancel (s : Option State) := s.bind fun x => edit rotation 99 x origin veto

/-- Manager signatures are unavailable in the ordinary and immediate
domains. The earlier, independently typed grant and successor claim remain. -/
def lost : Reconcile.Rules :=
  ⟨fun _ _ _ => false, fun _ =>
    ⟨fun _ _ _ _ => false, fun _ _ _ _ => false, fun _ _ => Example.w⟩⟩

theorem absent_manager : Reconcile.Lost lost 99 1 base := by
  intro _ _ _ _ _ _
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem delayed_recovery :
    plan (submitted 1 10) = some origin ∧
    (complete (submitted 1 10) 1 14).isNone = true ∧
    plan (complete (submitted 1 10) 1 15) = some successor ∧
    (complete (complete (submitted 1 10) 1 15) 1 16).isNone = true := by decide

/-- The immediate alternative stores only an ordinary pre-signed release.
Neither the release alone nor acceptance alone succeeds. -/
def instant : Reconcile.Consent := ⟨99, 1, origin, 0, 7, base.book 0, successor⟩
def instantResult (proofs : Reconcile.Examples.Evidence) :=
  (Reconcile.reset (Reconcile.Examples.rules proofs) 99 1 base instant).map Reconcile.State.era

theorem preauthorization :
    instantResult [(origin.key, .release, instant)] = none ∧
    instantResult [(successor.key, .accept, instant)] = none ∧
    instantResult (Reconcile.Examples.pair origin.key instant) = some successor := by decide

theorem fixed_destination :
    (start (evidence 1) 99 1 10 home { backup 1 with next := different }).isNone = true ∧
    (start (evidence 1) 99 1 10 home { backup 1 with extraWait := 0 }).isNone = true ∧
    (start (evidence 1) 99 2 10 home (backup 1)).isNone = true ∧
    (start (fun _ role _ => role == .claim) 99 1 10 home (backup 1)).isNone = true ∧
    (start (fun _ role _ => role == .grant) 99 1 10 home (backup 1)).isNone = true := by decide

/-- The original snapshot still contains both grant and claim, but the
local registration is gone. Nothing restores that registration by replay. -/
theorem restored_after_veto :
    (cancel (submitted 1 10)).isSome = true ∧
    (complete (cancel (submitted 1 10)) 1 15).isNone = true ∧
    ((cancel (submitted 1 10)).bind fun x =>
      start (evidence 1) 99 1 20 x (backup 1)).isNone = true := by decide

/-- A copied successor with the public grant has exactly the same claim
as the original. If the manager is silent, either can obtain control. -/
theorem copied_successor :
    plan (complete (submitted 1 10) 1 15) = some successor ∧
    (cancel (complete (submitted 1 10) 1 15)).isNone = true ∧
    (complete (cancel (submitted 1 10)) 1 15).isNone = true := by decide

/-- Same rotation delivered to A before maturity and B after finalization. -/
theorem split_delivery :
    plan (cancel (submitted 1 10)) = some origin ∧
    (complete (cancel (submitted 1 10)) 1 15).isNone = true ∧
    (complete (submitted 2 13) 2 15).isNone = true ∧
    plan (complete (submitted 2 13) 2 18) = some successor ∧
    (cancel (complete (submitted 2 13) 2 18)).isNone = true := by decide

/-- Owner and chain agree again when the surviving manager and recovered
manager both independently authorize the same next plan. -/
def next := Reconcile.Examples.finalPlan
def consentA := Reconcile.Examples.consent 1 200 next
def consentB : Reconcile.Consent :=
  ⟨99, 2, successor, 0, 7, (Reconcile.clean successor).book 0, next⟩
def rejoin (s : Option State) (n : Nat) (k : Key) (c : Reconcile.Consent) :=
  plan (s.bind fun x => reset (Reconcile.Examples.rules (Reconcile.Examples.pair k c)) 99 n x c)

theorem split_repaired :
    rejoin (cancel (submitted 1 10)) 1 (.reusable 1 200) consentA = some next ∧
    rejoin (complete (submitted 2 13) 2 18) 2 successor.key consentB = some next := by decide

/-- Concrete non-vacuity of the trace premises for a completed recovery. -/
theorem reachable_completion :
    Trace (evidence 1) 99 1 15 (idle (Reconcile.clean successor)) := by
  let pending : State := ⟨base, some ⟨backup 1, origin.key, 10⟩⟩
  have init : Trace (evidence 1) 99 1 10 home := .initial base 10 (Reconcile.clean_has_manager origin)
  have started : Trace (evidence 1) 99 1 10 pending :=
    .propose (r := backup 1) init (by rfl)
  exact .complete (.wait started (by decide)) (by rfl)

end Flat.Recovery.Examples
