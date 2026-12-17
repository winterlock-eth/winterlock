import FlatV.EditHistory
import Flat.External.Update

/-! The registration journal: `mix` is the stamp `_install` (and `_genesis`, reset) computes from
the prior stamp, the context of the new head and the facts; `refAt` names a registration;
`Linked` says replay agrees with the stored stamps at every live name. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

/-- The fixed-width registration format. Unsupported lists return zero,
which cannot equal a stamp accepted by the installation path. -/
def mix (s : Sevm) (plans : Nat → Nat) : Stamp.Mix := fun prior item =>
  let ref := item.child
  let context := contextHash (domainWord s (plans ref.era)) (rowId ⟨ref.group,ref.id⟩)
    item.head.val ref.epoch ref.index
  let bind := fun a b => (⟨bindHash prior.val context a b,Hk_lt _⟩ : Store.Digest)
  match item.facts with
  | [(.bootstrap,v)] => bind (factHash 0 (Agile.ident v)) 0
  | [(.grant,v)] => bind (factHash 1 (Agile.ident v)) 0
  | [(.grant,v),(.possession,w)] => bind (factHash 1 (Agile.ident v)) (factHash 2 (Agile.ident w))
  | [(.release,v),(.acceptance,w)] => bind (factHash 3 (Agile.ident v)) (factHash 4 (Agile.ident w))
  | _ => 0

def refAt (s : Sevm) (m : Agile.State) (r : Agile.Row) (h : Local.Group) :=
  External.name (domain s) m.ledger.current.base.era.height r.group r.id h

/-- The ghost registration table agrees with replay at every live name.
No assumption on stale rows or on the contents of the new journal. -/
def Linked (s : Sevm) (c : Codec) (m : Agile.State) (plans : Nat → Nat)
    (heads : Stamp.Heads) (j : External.Journal) : Prop :=
  ∀ r a h, Agile.row m r = some (a,h) →
    c.stamp m.ledger r h ≠ 0 ∧
    (Stamp.replay (mix s plans) heads j (some (refAt s m r h))).val = c.stamp m.ledger r h

end Blanc.Lift.FlatSafeOwner.Edit
