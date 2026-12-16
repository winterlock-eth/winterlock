import FlatV.SignEnvelope
import FlatV.SignRights
import FlatV.RowLaw

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
variable {s : Sevm}

def signer (s : Sevm) : Agile.Row := ⟨row s / 2^64,row s % 2^64⟩
/-- The row a vote reads: `rowAt(v.row)` on the state `b` the owner reads it in. -/
def voter (s : Sevm) (b : Devm) := rowView s b (row s)
def signature (s : Sevm) := s.data.sliceD (proofPtr s) (proofLen s) 0
def wallet (s : Sevm) : Account := ⟨chainOf s,account s⟩
def purpose (s : Sevm) : Purpose :=
  if kind s = 2 then .msg else .tx (nonce s) ⟨kind s % 2,Nat.mod_lt _ (by decide)⟩
def query (s : Sevm) (g : Local.Group) : Query :=
  ⟨(signer s).id,g.writes.length,wallet s,purpose s,asked s,(signature s).map UInt8.toNat⟩
def demand (s : Sevm) : Agile.Demand := ⟨wallet s,Agile.nonceOf (purpose s),asked s⟩
def request (s : Sevm) (m : Agile.State) (g : Local.Group) : Agile.Approval :=
  ⟨m.ledger.current.base.era,(signer s).group,g,query s g⟩

theorem rowId_signer (s : Sevm) : rowId (signer s) = row s := by
  unfold rowId signer
  dsimp
  omega

structure Allowed (s : Sevm) (b : Devm) : Prop where
  caller : account s ≠ 0
  scope : (voter s b).scope = 0 ∨ (voter s b).scope = account s
  right : (voter s b).rights &&& (if kind s = 2 then 16 else 8) ≠ 0

/-- Every field of a row but the key material and the stamp is read from storage alone: the
genesis row's other fields are constants. So two states with the same storage agree on them,
whatever code a call left behind. -/
theorem rowView_stored {a b : Devm} {z : Nat} (st : a.getStor = b.getStor) :
    (rowView s a z).id = (rowView s b z).id ∧ (rowView s a z).scope = (rowView s b z).scope ∧
    (rowView s a z).start = (rowView s b z).start ∧ (rowView s a z).height = (rowView s b z).height ∧
    (rowView s a z).rights = (rowView s b z).rights := by
  have stor : sto a s.currentTarget = sto b s.currentTarget := funext (sto_of_stor (congrFun st) s.currentTarget)
  unfold rowView rawRow genesisData
  simp only [stor]
  split_ifs <;> simp

/-- With the same storage and the same genesis key, the whole row agrees. -/
theorem rowView_keep {a b : Devm} {z : Nat} (st : a.getStor = b.getStor)
    (key : genesisMaterial s a = genesisMaterial s b) : rowView s a z = rowView s b z := by
  have stor : sto a s.currentTarget = sto b s.currentTarget := funext (sto_of_stor (congrFun st) s.currentTarget)
  unfold rowView rawRow genesisData storedEpoch
  rw [stor, key]

theorem planWord_keep {a b : Devm} (st : a.getStor = b.getStor)
    (key : genesisMaterial s a = genesisMaterial s b) : planWord s a = planWord s b := by
  have stor : sto a s.currentTarget = sto b s.currentTarget := funext (sto_of_stor (congrFun st) s.currentTarget)
  unfold planWord
  rw [stor, key]

theorem allowed_keep {a b : Devm} (st : a.getStor = b.getStor) (allow : Allowed s a) : Allowed s b := by
  obtain ⟨_,scope,_,_,rights⟩ := rowView_stored (s := s) (z := row s) st
  refine ⟨allow.caller,?_,?_⟩
  · rw [voter,← scope]
    exact allow.scope
  · rw [voter,← rights]
    exact allow.right

def Index (s : Sevm) (r : RowData) (idx : Nat) : Prop :=
  r.height = 0 ∧ kind s ≠ 1 ∧ idx = 0 ∨
  r.height ≠ 0 ∧ kind s ≠ 2 ∧ r.start ≤ nonce s ∧ nonce s - r.start < 2^(r.height-1) ∧
  idx = 2*(nonce s - r.start) + kind s

end Blanc.Lift.FlatSafeOwner.Sign
