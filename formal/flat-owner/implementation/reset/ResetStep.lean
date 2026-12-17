import FlatV.ResetModel

/-! The model side of a reset: with both statements checked under the oracle that binds
the call's two deadlines, and the block time within both, the deadline model's reset step
leads to the fresh book, and the successor manages it. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {k : Credential} {g : Local.Group}

/-- The oracle of the call: each management statement checked with the deadline the call
carries for it. -/
abbrev oracle (e : Deadline.Env) (s : Sevm) (m : Agile.State) : Agile.Env := e.signing (action s m)

theorem manager_of_acceptance
    (accepted : Agile.checkKey (oracle e s m) m.catalog (plan s).key (.reset .accept (consent s m))
      ((acceptBytes s).map UInt8.toNat) = true) :
    Agile.manager (oracle e s m) (next s m) (heir s) = true := by
  have active := (Bool.and_eq_true_iff.mp accepted).1
  have enabled := of_decide_eq_true (Bool.and_eq_true_iff.mp active).1
  have row : Agile.row (next s m) (heir s) = some (managerKey s,newGroup s) := by
    simp only [Agile.row,next,Recovery.idle,Reconcile.clean,plan,Local.bootstrap,↓reduceIte,
      Local.Group.get,Local.Group.put,Local.lookup,Option.map_some]
    rfl
  rw [Agile.manager,row]
  change Agile.active (oracle e s m) (Agile.afterReset m.catalog (scheme (plan s).key))
    (scheme (plan s).key) = true
  simpa [Agile.active,Agile.afterReset,Agile.only,enabled] using active

/-- Both checks, the release right, the higher era and a new key give the deadline model's
reset step at any time within both deadlines; the successor manages the result. -/
theorem step {now : Nat} (found : Agile.row m (actor s) = some (k,g)) (power : k.rights.canRelease = true)
    (advance : m.ledger.current.base.era.height < (plan s).height) (distinct : k.key ≠ (plan s).key)
    (released : Agile.checkKey (oracle e s m) m.catalog k.key (.reset .release (consent s m))
      ((releaseBytes s).map UInt8.toNat) = true)
    (accepted : Agile.checkKey (oracle e s m) m.catalog (plan s).key (.reset .accept (consent s m))
      ((acceptBytes s).map UInt8.toNat) = true)
    (releaseOpen : now ≤ releaseDeadline s) (acceptOpen : now ≤ acceptDeadline s) :
    Deadline.step e (domain s) now m (action s m) (heir s) = some (next s m) ∧
      Agile.manager (oracle e s m) (next s m) (heir s) = true := by
  have manager := manager_of_acceptance accepted
  have ready : Reconcile.ready
      (Agile.rules (oracle e s m) (domain s) m.catalog ((releaseBytes s).map UInt8.toNat)
        ((acceptBytes s).map UInt8.toNat))
      (domain s).owner (domain s).chain m.ledger.current.base (consent s m) = true := by
    unfold Agile.row at found
    simp only [Reconcile.ready,consent,found,domain,Agile.rules,power]
    simpa [consent,advance,distinct] using And.intro released accepted
  have candidate : Agile.candidate (oracle e s m) (domain s) m (Deadline.plain (action s m)) =
      some (next s m) := by
    rw [action,Deadline.plain,Agile.candidate,replace,Recovery.reset,Reconcile.reset,ite_eq_left ready]
    rfl
  have plainStep : Agile.step (e.signing (action s m)) (domain s) m (Deadline.plain (action s m)) (heir s) =
      some (next s m) := by
    rw [Agile.step,candidate]
    simp [Option.filter,manager]
  refine ⟨deadline_step plainStep ?_,manager⟩
  intro x mem
  simp only [action,Deadline.Action.deadlines,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · exact releaseOpen
  · exact acceptOpen

end Blanc.Lift.FlatSafeOwner.Reset
