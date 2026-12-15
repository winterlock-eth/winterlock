import FlatV.ConfigProof
import FlatV.EditEnvironment

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

def survivor (s : Sevm) : Agile.Row := ⟨cdw s 292 / 2^64,cdw s 292 % 2^64⟩
theorem rowId_survivor (s : Sevm) : rowId (survivor s) = cdw s 292 := by
  unfold rowId survivor
  dsimp
  omega

def target (s : Sevm) : Scheme :=
  if (proposed s).oneTime then .oneTime (targetId s) else .reusable (targetId s)

theorem ident_target (s : Sevm) : Agile.ident (target s) = targetId s := by
  unfold target
  split <;> rfl

theorem kind_target (s : Sevm) : Agile.kind (target s) = (proposed s).oneTime := by
  unfold target
  cases (proposed s).oneTime <;> rfl

def switch (s : Sevm) : Agile.Switch := if cdw s 228 = 0 then .retire else .enable
def order (s : Sevm) (m : Agile.State) (g : Local.Group) : Agile.Order :=
  ⟨m.ledger.current.base.era,actor s,g,target s,switch s⟩

def next (s : Sevm) (m : Agile.State) : Agile.State :=
  ⟨m.ledger,fun v => if v = target s then Agile.switchPhase (switch s) else m.catalog v⟩

def action (s : Sevm) (m : Agile.State) (g : Local.Group) :=
  Agile.Action.configure (order s m g) (Edit.bytesAt s 260)

def modelDigest (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) :=
  let r := order s m g
  let body := Hk (be 32 (Agile.ident r.target) ++ be 32 (if r.action == .enable then 1 else 0))
  statementWord (domainWord s (c.plan r.era)) 0 (rowId r.signer)
    (c.stamp m.ledger r.signer r.stamp) body

end Blanc.Lift.FlatSafeOwner.Config
