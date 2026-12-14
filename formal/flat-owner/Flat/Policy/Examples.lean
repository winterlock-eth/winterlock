import Flat.Policy.Compact
import Flat.Recovery.Examples

/-! Two genuine reset paths to D, then the same device installed by D.
One Safe accepts both. Another requires immediate management approval. -/
namespace Flat.Policy.Examples
open Reconcile.Examples (origin successor add device)
open Recovery.Examples (instant evidence backup)

def grant := Reconcile.Examples.rules (Reconcile.Examples.pair origin.key instant)
def direct := replace grant 99 1 (beginAt origin) instant
def delayed :=
  (propose (evidence 1) 99 1 10 (beginAt origin) (backup 1)).bind (recover 99 1 15)

def withDevice (l : Option Ledger) := l.bind fun s => change grant 99 s successor add
def registration := (Local.Group.mk 0 []).put 1 (some device)
def approval (safe : Nat) : Query := ⟨1, 1, ⟨1, safe⟩, .tx 10 0, 123, []⟩
def consumer : Policy := fun account (role, _) => account.safe != 42 || role != .recovery
def verdict (l : Option Ledger) (safe : Nat) :=
  (withDevice l).map fun s =>
    accepts consumer grant 99 ⟨1, safe⟩ s successor 1 registration (approval safe)

theorem identical_owner_state :
    (withDevice direct).map Ledger.current = (withDevice delayed).map Ledger.current := by rfl

theorem different_policies :
    verdict direct 42 = some true ∧ verdict delayed 42 = some false ∧
    verdict direct 43 = some true ∧ verdict delayed 43 = some true := by decide

/-- No function of the current owner state, for this fixed request, can
reproduce the history-sensitive decision in both cases. -/
theorem state_alone_insufficient (f : Recovery.State → Bool) :
    ¬ ((withDevice direct).map (fun x => f x.current) = verdict direct 42 ∧
       (withDevice delayed).map (fun x => f x.current) = verdict delayed 42) := by
  rintro ⟨h, h'⟩
  have he : verdict direct 42 = verdict delayed 42 := h.symm.trans h'
  rw [different_policies.1, different_policies.2.1] at he
  contradiction

theorem direct_trace :
    ∃ l, withDevice direct = some l ∧ Trace 99 1 (evidence 1) 15 l := by
  let d := (direct.get (by decide))
  have hd : Trace 99 1 (evidence 1) 15 d :=
    .direct (w := grant) (c := instant) (.genesis 15 origin) (by rfl)
  let x := (withDevice direct).get (by decide)
  exact ⟨x, rfl, .update (w := grant) (era := successor) (p := add) hd (by rfl)⟩

theorem delayed_trace :
    ∃ l, withDevice delayed = some l ∧ Trace 99 1 (evidence 1) 15 l := by
  let pending := (propose (evidence 1) 99 1 10 (beginAt origin) (backup 1)).get (by decide)
  have started : Trace 99 1 (evidence 1) 10 pending :=
    .request (r := backup 1) (.genesis 10 origin) (by rfl)
  let d := delayed.get (by decide)
  have hd : Trace 99 1 (evidence 1) 15 d := .complete (.wait started (by decide)) (by rfl)
  let x := (withDevice delayed).get (by decide)
  exact ⟨x, rfl, .update (w := grant) (era := successor) (p := add) hd (by rfl)⟩

end Flat.Policy.Examples
