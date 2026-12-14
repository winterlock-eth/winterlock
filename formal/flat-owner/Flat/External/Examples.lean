import Flat.External.Comparison
import Flat.Agile.Examples

/-! Two executable runs with identical bootstrap and final Core, but
different managers issuing exactly the same laptop row. Test-only
signature tags from Agile.Examples. No real receipt verifier is assumed. -/
namespace Flat.External.Examples
open Agile Policy
open Agile.Examples (mgr domain device msg env team config)
open Policy.Migration (first empty newManager laptop)
def plan := Policy.Migration.genesis
def other := empty.put 8 (some newManager)
def add := Agile.Examples.write ⟨⟨0,7,first,1,.set empty 8 (some newManager)⟩,[],[]⟩
def install (byOther : Bool) :=
  let target := Local.Op.set empty 1 (some (laptop device))
  let req : Local.Request := if byOther then ⟨1,8,other,device.group,target⟩
    else ⟨0,7,first,device.group,target⟩
  Agile.Examples.write ⟨req,[],[]⟩

def actions (byOther : Bool) :=
  [config first (.reusable 2),add,config first (.reusable 4),install byOther]

def applyOne (old : Core × Journal) (act : Action) : Option (Core × Journal) :=
  (applyAction env domain old.1 act mgr).map fun t =>
    (t,record old.2 (emitted domain old.1 act))

def run (byOther : Bool) := (actions byOther).foldlM applyOne
  (erase (Agile.initial plan),[genesis domain plan])

def direct := (run false).get (by decide)
def indirect := (run true).get (by decide)
def demand : Demand := ⟨team,none,124⟩
def decision (c : Core) (pol : Policies) (auth : Auth) (links : List Link) :=
  accept pol .sequential auth env domain c demand (msg team) links

def strict : Policies := fun _ => some ⟨.history 6,fun x => x != (.grant,.reusable 2)⟩
def permissive : Policies := fun _ => some ⟨.history 6,fun _ => true⟩
def current : Policies := fun _ => some ⟨.current,fun _ => true⟩
def included (journal : Journal) : Auth := fun l => journal.contains l
-- The direct grant skips the unrelated installation of the second manager.
def short := direct.2.take 1 ++ direct.2.drop 2

theorem same_owner : direct.1 = indirect.1 := by rfl

theorem different_verdict :
    decision direct.1 strict (included direct.2) short = true ∧
    decision indirect.1 strict (included indirect.2) indirect.2 = false ∧
    decision indirect.1 permissive (included indirect.2) indirect.2 = true := by decide

theorem current_only :
    decision direct.1 current (fun _ => false) [] = true ∧
    decision indirect.1 current (fun _ => false) [] = true := by decide

theorem untrusted_history :
    decision indirect.1 strict (fun _ => true) short = true ∧
    decision indirect.1 strict (included indirect.2) short = false := by decide

theorem missing_parent :
    decision indirect.1 permissive (included indirect.2) (indirect.2.take 1) = false ∧
    decision indirect.1 permissive (included (indirect.2.take 2)) indirect.2 = false ∧
    decision indirect.1 permissive (included indirect.2) indirect.2.reverse = false := by decide

theorem current_state_insufficient (decideFromCore : Core → Bool) :
    ¬ (decideFromCore direct.1 = decision direct.1 strict (included direct.2) short ∧
       decideFromCore indirect.1 = decision indirect.1 strict (included indirect.2) indirect.2) := by
  rw [different_verdict.1,different_verdict.2.1,same_owner]
  simp

end Flat.External.Examples
