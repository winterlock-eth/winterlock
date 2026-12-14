import Flat.Agile.Machine
import Flat.Policy.Migration

/-! Small executable fixtures, arbitrary IDs and test tags. The digest and
history hash here are deliberately weak. Only the universal theorems use
collision hypotheses. No cryptographic security follows from these tags. -/
namespace Flat.Agile.Examples

open Policy
open Policy.Migration (genesis first changed newManager rotate grant
  enrol deviceStamp message account tx)

def device := Policy.Migration.fresh
def domain : Domain := ⟨99,1⟩
def mgr : Row := ⟨0,7⟩
def wallet := account 1 41
def team := account 1 42

def observed (v : Scheme) : Descriptor := ⟨kind v,10,ident v,20,30,40⟩
def env : Env where
  digest := Descriptor.codeHash
  observe := fun v => some (observed v)
  verify := fun k stmt sig => match stmt with
    | .configure d _ => sig == [1, d.chain]
    | .edit d _ _ => sig == [2, d.chain]
    | .possession d _ _ => sig == [3, d.chain]
    | .reset .release _ => sig == [4]
    | .reset .accept _ => sig == [5]
    | .reusable d _ _ _ _ _ a .msg hash => match k with
      | .reusable v pk => sig == [v, pk, d.owner, d.chain, a.safe, hash]
      | _ => false
    | .leaf d _ _ _ _ _ a idx hash => match k with
      | .wots v pk .. => sig == [v, pk, d.owner, d.chain, a.safe, idx, hash]
      | _ => false
    | _ => false

def hash : Hash := ⟨0,fun fact n =>
  n * 17 + (if fact = (.grant,.reusable 1) then 2 else 1)⟩
def setup := initial genesis
def config (x : Local.Group) (v : Scheme) (op : Switch := .enable) : Action :=
  .configure ⟨genesis,mgr,x,v,op⟩ [1,1]
def write (p : Local.Packet) : Action :=
  .edit genesis {p with sig := [2,1], accept := [3,1]}
def execute (ops : List Action) : Option Machine :=
  ops.foldlM (fun s a => commit hash env domain s a mgr) (start hash genesis)
def prepare := [config first (.reusable 2), write rotate, config changed (.reusable 1) .retire]
def grantDevice := prepare ++ [config changed (.reusable 4), write (grant changed device)]
def firstTree := write (enrol device (deviceStamp device) wallet)
def both := grantDevice ++ [config changed (.oneTime 6),firstTree,
  write (enrol device (Policy.Migration.append device (deviceStamp device) wallet) team)]
def pay (a : Account) : Approval :=
  ⟨genesis,device.group,Policy.Migration.stamp device a,tx device a⟩
def msg (a : Account) : Approval :=
  ⟨genesis,device.group,deviceStamp device,message device a⟩
def demand (a : Account) : Demand := ⟨a,some 10,123⟩
def acceptAll : Filter := ⟨.current,fun _ => true⟩
def strict : Filter := ⟨.history 6,fun item => item != (.grant,.reusable 1)⟩
def policies : Policies := fun a => some (if a = team then strict else acceptAll)
def view (ops : List Action) (m : Demand) (a : Approval) (xs : Path := [])
    (policy : Policies := policies) (e : Env := env) : Option Bool :=
  (execute ops).map fun s => vote hash policy e domain s m a xs
def path : Path := [(.grant,.reusable 4),(.grant,.reusable 2),(.possession,.reusable 4),
  (.grant,.reusable 1),(.possession,.reusable 2),(.bootstrap,.reusable 1)]

theorem cannot_retire_last :
    (execute [config first (.reusable 1) .retire]).isSome = false ∧
    (execute prepare).isSome = true ∧
    (execute (prepare ++ [config changed (.reusable 1)])).isSome = false := by decide

theorem no_shortcuts :
    (execute [write rotate]).isSome = false ∧
    (execute [config first (.reusable 2),.edit genesis {rotate with sig := [2,1]}]).isSome = false ∧
    (execute (grantDevice ++ [firstTree])).isSome = false ∧
    (execute (grantDevice ++ [.configure ⟨genesis,⟨device.group,1⟩,deviceStamp device,
      .oneTime 6,.enable⟩ [1,1]])).isSome = false := by decide

theorem chain_domain :
    (step env ⟨99,2⟩ setup (config first (.reusable 2)) mgr).isSome = false ∧
    (step env domain setup (config first (.reusable 2)) mgr).isSome = true := by decide

theorem both_safes :
    view both (demand wallet) (pay wallet) = some true ∧
    view both ⟨wallet,none,124⟩ (msg wallet) = some true ∧
    view both (demand team) (pay team) path = some false ∧
    view both (demand team) (pay team) path (fun _ => some ⟨.history 6, fun _ => true⟩) =
      some true := by decide

theorem no_fallback :
    view both (demand team) (pay team) path.tail = some false ∧
    view both (demand team) (pay team) (path.set 3 (.grant,.reusable 2)) = some false ∧
    view both (demand team) (pay team) path (fun _ => some ⟨.history 5,fun _ => true⟩) = some false ∧
    view both (demand wallet) (pay wallet) [] (fun _ => none) = some false ∧
    view both (demand team) (pay wallet) [] (fun _ => some acceptAll) = some false ∧
    view both ⟨wallet,none,123⟩ (pay wallet) = some false := by decide

def drift : Env := {env with observe := fun v => some {observed v with codeHash := 0}}

theorem runtime_changed :
    view both (demand wallet) (pay wallet) [] policies drift = some false := by decide

def off := both ++ [config changed (.oneTime 6) .retire]
def retiredGroup := both ++ [write ⟨⟨0,7,changed,device.group,.retire 0⟩,[],[]⟩]
theorem distinct_retirements :
    view off (demand wallet) (pay wallet) = some false ∧
    view off ⟨wallet,none,124⟩ (msg wallet) = some true ∧
    view retiredGroup (demand wallet) (pay wallet) = some false ∧
    view retiredGroup ⟨wallet,none,124⟩ (msg wallet) = some false := by decide

def next : Reconcile.Plan := ⟨1,0,7,9,900⟩
def consent : Reconcile.Consent := ⟨99,1,genesis,0,7,changed,next⟩
def recovery := both ++ [config changed (.reusable 9),.reset consent [4] [5]]

theorem reset :
    view recovery (demand wallet) (pay wallet) = some false ∧
    (execute recovery).map (fun s => (s.state.catalog (.reusable 1), s.state.catalog (.oneTime 6),
      s.state.catalog (.reusable 9))) = some (.retired,.fresh,.enabled) ∧
    (execute (recovery ++ [config changed (.reusable 4)])).isSome = false ∧
    (execute (both ++ [.reset consent [4] [5]])).isSome = false := by decide

def split := off ++ [config changed (.reusable 9),.reset consent [4] [5]]
def alignBan : Action := .configure
  ⟨next,mgr,(Reconcile.clean next).book 0,.oneTime 6,.retire⟩ [1,1]
def phase (ops : List Action) := (execute ops).map fun s => s.state.catalog (.oneTime 6)

theorem split_bans :
    phase recovery = some .fresh ∧ phase split = some .retired ∧
    phase (recovery ++ [alignBan]) = some .retired ∧
    phase (split ++ [alignBan]) = none := by decide

end Flat.Agile.Examples
