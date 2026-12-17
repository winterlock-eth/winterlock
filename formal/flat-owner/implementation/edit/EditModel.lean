import FlatV.EditView
import FlatV.RetireBridge

/-! The edit call in the deadline model: the rows it names, the request it makes, the call with
the grant's deadline and both proofs, and the state it leads to. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
variable {s : Sevm} {b d : Devm} {m : Agile.State} {g : Local.Group} {r : Agile.Row}

def target (s : Sevm) : Agile.Row := ⟨cdw s 36 / 2^64, cdw s 36 % 2^64⟩
def survivor (s : Sevm) : Agile.Row := ⟨cdw s 324 / 2^64, cdw s 324 % 2^64⟩

theorem rowId_target (s : Sevm) : rowId (target s) = cdw s 36 := by
  unfold rowId target
  dsimp only
  omega

theorem rowId_survivor (s : Sevm) : rowId (survivor s) = cdw s 324 := by
  unfold rowId survivor
  dsimp only
  omega

/-- The six submitted words (`next`) as row fields. -/
def submitted (s : Sevm) : RowData :=
  ⟨keyWord s 68 0, keyWord s 68 32, keyWord s 68 64, keyWord s 68 96, keyWord s 68 128, keyWord s 68 160, 0, 0, 0⟩

/-- The target's stored row after the call: the five words at `rows[target]` as `_load` decodes them. -/
def storedRow (s : Sevm) (d : Devm) : RowData := loadData (sto d s.currentTarget) (mapSlot (cdw s 36) 3)

/-- The credential the target row holds after the call, decoded from its stored words. Under
`Separated` it is also `rowAt(target)`'s (`installed_live`). -/
def installed (s : Sevm) (d : Devm) : Credential := rowCredential (chainOf s) (storedRow s d)

/-- The target's new value in the model: none for a deletion (zero profile). -/
def replacement (s : Sevm) (d : Devm) : Option Credential :=
  if keyWord s 68 0 = 0 then none else some (installed s d)

def changeRequest (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) : Local.Request :=
  ⟨(actor s).group, (actor s).id, g, (target s).group,
    .set (m.ledger.current.base.book (target s).group) (target s).id (replacement s d)⟩

/-- The grant's proof (`grant.proof`) as calldata bytes. -/
def grantBytes (s : Sevm) : Bytes := s.data.sliceD (grantPtr s).toNat (grantLen s).toNat 0

/-- The possession proof as calldata bytes. -/
def possessionBytes (s : Sevm) : Bytes := s.data.sliceD (slicePtr s 292).toNat (sliceLen s 292).toNat 0

/-- A `bytes` argument whose offset word is at `field`, as a model signature. -/
def bytesAt (s : Sevm) (field : Nat) : Sig :=
  (s.data.sliceD (slicePtr s field).toNat (sliceLen s field).toNat 0).map UInt8.toNat

theorem bytesAt_possession (s : Sevm) : bytesAt s 292 = (possessionBytes s).map UInt8.toNat := rfl

/-- The model's edit call: the request, the grant's deadline and proof, and the possession proof
(which signs the grant's deadline too). -/
def action (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) : Deadline.Action :=
  .edit m.ledger.current.base.era (changeRequest s d m g) ⟨grantDeadline s, (grantBytes s).map UInt8.toNat⟩
    (bytesAt s 292)

/-- The target group after the write. -/
def newPrefix (s : Sevm) (d : Devm) (m : Agile.State) : Local.Group :=
  (m.ledger.current.base.book (target s).group).put (target s).id (replacement s d)

def updated (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) : Agile.State :=
  let req := changeRequest s d m g
  let base := m.ledger.current.base
  ⟨⟨⟨⟨base.era, Local.commit base.book req⟩, m.ledger.current.pending⟩,
    revised m.ledger req⟩, m.catalog⟩

theorem result_eq : Local.result (changeRequest s d m g).op = newPrefix s d m := rfl

theorem updated_group :
    (updated s d m g).ledger.current.base.book (target s).group = newPrefix s d m := by
  simp only [updated, Local.commit, changeRequest, ↓reduceIte]
  rfl

theorem updated_book_other {group : Nat} (ne : group ≠ (target s).group) :
    (updated s d m g).ledger.current.base.book group = m.ledger.current.base.book group := by
  simp only [updated, Local.commit, changeRequest, ite_eq_right ne]

theorem updated_target :
    Agile.row (updated s d m g) (target s) = (replacement s d).map (fun k => (k, newPrefix s d m)) := by
  rw [Agile.row, updated_group]
  simp only [newPrefix, Local.Group.put, Local.Group.get, Local.lookup, ↓reduceIte]

theorem updated_other (ne : r ≠ target s) : Agile.row (updated s d m g) r = Agile.row m r := by
  by_cases same : r.group = (target s).group
  · have diff : r.id ≠ (target s).id := by
      intro id
      exact ne (congrArg₂ Agile.Row.mk same id)
    rw [Agile.row, Agile.row, same, updated_group]
    simp only [newPrefix, Local.get_other _ _ diff]
  rw [Agile.row, Agile.row, updated_book_other same]

theorem updated_era : (updated s d m g).ledger.current.base.era = m.ledger.current.base.era := rfl

theorem updated_catalog : (updated s d m g).catalog = m.catalog := rfl

end Blanc.Lift.FlatSafeOwner.Edit
