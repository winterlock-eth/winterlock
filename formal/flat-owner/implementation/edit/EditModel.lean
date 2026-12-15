import FlatV.EditProof
import FlatV.RetireBridge

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

def target (s : Sevm) : Agile.Row := ⟨cdw s 36 / 2^64,cdw s 36 % 2^64⟩
def survivor (s : Sevm) : Agile.Row := ⟨cdw s 324 / 2^64,cdw s 324 % 2^64⟩

theorem rowId_target (s : Sevm) : rowId (target s) = cdw s 36 := by
  unfold rowId target
  dsimp
  omega

theorem rowId_survivor (s : Sevm) : rowId (survivor s) = cdw s 324 := by
  unfold rowId survivor
  dsimp
  omega

def installed (s : Sevm) (d : Devm) :=
  Flat.Storage.credential (chainOf s) (row s d (mapSlot (cdw s 36) 3))

def replacement (s : Sevm) (d : Devm) : Option Credential :=
  if keyWord s 68 0 = 0 then none else some (installed s d)

def changeRequest (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) : Local.Request :=
  ⟨(actor s).group, (actor s).id, g, (target s).group,
    .set (m.ledger.current.base.book (target s).group) (target s).id (replacement s d)⟩

def bytesAt (s : Sevm) (field : Nat) : Sig :=
  (s.data.sliceD (slicePtr s field).toNat (sliceLen s field).toNat 0).map UInt8.toNat

def packet (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) : Local.Packet :=
  ⟨changeRequest s d m g, bytesAt s 260, bytesAt s 292⟩

def updated (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) : Agile.State :=
  let req := changeRequest s d m g
  let base := m.ledger.current.base
  ⟨⟨⟨⟨base.era, Local.commit base.book req⟩, m.ledger.current.pending⟩,
    revised m.ledger req⟩,m.catalog⟩

end Blanc.Lift.FlatSafeOwner.Edit
