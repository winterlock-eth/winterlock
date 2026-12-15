import FlatV.SignEnvelope
import FlatV.EditEnvironment

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

def signer (s : Sevm) : Agile.Row := ⟨row s / 2^64,row s % 2^64⟩
def voter (s : Sevm) (b : Devm) := lookupData (words s b) (row s)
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

def Index (s : Sevm) (r : RowData) (idx : Nat) : Prop :=
  r.height = 0 ∧ kind s ≠ 1 ∧ idx = 0 ∨
  r.height ≠ 0 ∧ kind s ≠ 2 ∧ r.start ≤ nonce s ∧ nonce s - r.start < 2^(r.height-1) ∧
  idx = 2*(nonce s - r.start) + kind s

end Blanc.Lift.FlatSafeOwner.Sign
