import Flat.Boundary.Guard
import Flat.Agile.Examples

namespace Flat.Boundary.Examples
open Agile Policy
open Agile.Examples (hash domain execute env both demand pay wallet team policies acceptAll path)

def advisory (p : Policies) (a : Approval) (xs : Path) :=
  (execute both).map fun s => preview hash p .sequential domain s (demand team) a xs

def actual (p : Policies) (protocol : Protocol) (a : Approval) (xs : Path) :=
  (execute both).map fun s => consume hash p protocol env domain s (demand team) a xs

def openNow : Policies := fun _ => some acceptAll
def dummy := {pay team with q := {(pay team).q with sig := []}}

theorem preview_is_not_authority :
    advisory openNow dummy [] = some true ∧
    actual openNow .sequential dummy [] = some false ∧
    actual openNow .sequential (pay team) [] = some true := by decide

theorem cannot_infer_compatibility_from_nonce :
    actual openNow .sequential (pay team) [] = some true ∧
    actual openNow .unestablished (pay team) [] = some false := by decide

theorem changing_policy :
    advisory openNow (pay team) [] = some true ∧
    actual policies .sequential (pay team) path = some false ∧
    actual (fun _ => none) .sequential (pay team) [] = some false := by decide

def config (s : Machine) : Guard.Config :=
  ⟨team,[99],1,fun tx => tx.body,fun o => if o = 99 then some (env,s) else none,
    fun _ => (pay team).era, fun _ => path⟩
def request : Safe.Attempt :=
  let a := pay team
  ⟨⟨team,10,123⟩,[⟨99,a.group,a.stamp,a.q⟩],true,false,true⟩
def result (guarded : Bool) : Option Bool :=
  (execute both).map fun s =>
    let c := config s
    Safe.commits (Guard.plain c) 10
      (if guarded then Guard.guarded c hash policies request else request)

/-- A bare owner success cannot enforce a treasury's historical rule. -/
theorem missing_enforcement : result false = some true ∧ result true = some false := by decide

end Flat.Boundary.Examples
