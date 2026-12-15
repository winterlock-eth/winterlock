import FlatV.ResetModel

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {k : Credential} {g : Local.Group} {r : Agile.Row}

/-- Both roles use the pre-reset catalog and sign the same consent. -/
theorem checked {role : Reconcile.Role} {field digest : Nat} {key : Edit.SigningKey}
    (hash : c.slot = mapSlot) (rep : RepAt c (words s b) m r (scheme k.key))
    (env : Edit.Interprets s b e (scheme k.key))
    (sound : Edit.SoundFor s b e k digest (.reset role (consent s m)))
    (eq : key = Edit.signing k) (auth : Config.Approved s b key digest field) :
    Agile.checkKey e m.catalog k.key (.reset role (consent s m)) (Edit.bytesAt s field) = true := by
  subst key
  obtain ⟨gate,cap,after,same,matched,reply⟩ := auth
  refine Bool.and_eq_true_iff.mpr ⟨Edit.active_of_check hash rep env gate same matched,?_⟩
  apply sound after _ same matched
  · rw [sliceD_length]
    exact cap
  exact reply

theorem manager_of_acceptance
    (accepted : Agile.checkKey e m.catalog (plan s).key (.reset .accept (consent s m))
      (Edit.bytesAt s 196) = true) :
    Agile.manager e (next s m) (heir s) = true := by
  have active := (Bool.and_eq_true_iff.mp accepted).1
  have enabled := of_decide_eq_true (Bool.and_eq_true_iff.mp active).1
  have row : Agile.row (next s m) (heir s) = some (managerKey s,newGroup s) := by
    simp only [Agile.row,next,Recovery.idle,Reconcile.clean,plan,Local.bootstrap,↓reduceIte,
      Local.Group.get,Local.Group.put,Local.lookup,Option.map_some]
    rfl
  rw [Agile.manager,row]
  change Agile.active e (Agile.afterReset m.catalog (scheme (plan s).key))
    (scheme (plan s).key) = true
  simpa [Agile.active,Agile.afterReset,Agile.only,enabled] using active

theorem step (found : Agile.row m (actor s) = some (k,g)) (power : k.rights.canRelease = true)
    (advance : m.ledger.current.base.era.height < (plan s).height) (distinct : k.key ≠ (plan s).key)
    (released : Agile.checkKey e m.catalog k.key (.reset .release (consent s m))
      (Edit.bytesAt s 164) = true)
    (accepted : Agile.checkKey e m.catalog (plan s).key (.reset .accept (consent s m))
      (Edit.bytesAt s 196) = true) :
    Agile.step e (domain s) m (action s m) (heir s) = some (next s m) ∧
      Agile.manager e (next s m) (heir s) = true := by
  have manager := manager_of_acceptance accepted
  have ready : Reconcile.ready
      (Agile.rules e (domain s) m.catalog (Edit.bytesAt s 164) (Edit.bytesAt s 196))
      (domain s).owner (domain s).chain m.ledger.current.base (consent s m) = true := by
    unfold Agile.row at found
    simp only [Reconcile.ready,consent,found,domain,Agile.rules,power]
    simpa [consent,advance,distinct] using And.intro released accepted
  have candidate : Agile.candidate e (domain s) m (action s m) = some (next s m) := by
    rw [action,Agile.candidate,replace,Recovery.reset,Reconcile.reset,ite_eq_left ready]
    rfl
  refine ⟨?_,manager⟩
  rw [Agile.step,candidate]
  simp [Option.filter,manager]

end Blanc.Lift.FlatSafeOwner.Reset
