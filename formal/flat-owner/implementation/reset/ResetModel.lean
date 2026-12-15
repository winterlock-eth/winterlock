import FlatV.ResetPath
import FlatV.EditEnvironment

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

def heir (s : Sevm) : Agile.Row := ⟨cdw s 68 / 2^64,cdw s 68 % 2^64⟩
theorem rowId_heir (s : Sevm) : rowId (heir s) = cdw s 68 := by
  unfold rowId heir
  dsimp
  omega

def plan (s : Sevm) : Reconcile.Plan :=
  ⟨cdw s 36,(heir s).group,(heir s).id,cdw s 100,cdw s 132⟩

def consent (s : Sevm) (m : Agile.State) : Reconcile.Consent :=
  ⟨ownerOf s,chainOf s,m.ledger.current.base.era,(actor s).group,(actor s).id,
    m.ledger.current.base.book (actor s).group,plan s⟩

def action (s : Sevm) (m : Agile.State) :=
  Agile.Action.reset (consent s m) (Edit.bytesAt s 164) (Edit.bytesAt s 196)

def managerKey (s : Sevm) := firstKey (cdw s 100) (cdw s 132)

def newGroup (s : Sevm) : Local.Group :=
  ⟨0,[((heir s).id,some (managerKey s))]⟩

def next (s : Sevm) (m : Agile.State) : Agile.State :=
  let p := plan s
  let history := extend m.ledger (actor s).group (actor s).id .release [(.acceptance,scheme p.key)]
  ⟨⟨Recovery.idle (Reconcile.clean p),Flat.Policy.singleton p history⟩,
    Agile.afterReset m.catalog (scheme p.key)⟩

def modelDigest (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) (role : Nat) :=
  let h := (consent s m).expected
  let body := Hk (be 32 (Edit.historyHead (actor s).group h) ++ be 32 h.epoch ++
    be 32 h.writes.length ++ be 32 (plan s).height ++ be 32 (rowId (heir s)) ++
    be 32 (plan s).verifier ++ be 32 (plan s).pk)
  statementWord (domainWord s (c.plan m.ledger.current.base.era)) (4+role)
    (rowId (actor s)) (c.stamp m.ledger (actor s) g) body

end Blanc.Lift.FlatSafeOwner.Reset
