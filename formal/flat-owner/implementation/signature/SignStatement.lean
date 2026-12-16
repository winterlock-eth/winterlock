import FlatV.SignRights

/-! What a vote signs: `_statementOf(Op.Approve, v.row, r.stamp, keccak256(abi.encode(v)))` with the
signing row's stamp as `rowAt` returned it (contract 05870c16 reads the row once). -/
namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {s : Sevm}

/-- `abi.encode(v)` of the six vote words. -/
def voteBytes (s : Sevm) (asked : Nat) (n : B256) :=
  be 32 (row s) ++ be 32 (account s) ++ be 32 asked ++
  be 32 (if kind s = 2 then 1 else 0) ++ be 32 n.toNat ++
  be 32 (if kind s = 2 then 0 else kind s)

/-- The approval statement over a given stamp. Approve is operation 6. -/
def approvalWord (s : Sevm) (b : Devm) (stamp asked : Nat) (n : B256) : Nat :=
  statementWord s (planWord s b % 2^256) 6 (row s) (stamp % 2^256) (Hk (voteBytes s asked n))

/-- The digest a vote signs: the approval statement over the signing row's stamp. -/
def approvalDigest (s : Sevm) (b : Devm) (asked : Nat) (n : B256) : Nat :=
  approvalWord s b (rowView s b (row s)).stamp asked n

theorem approvalWord_state {a b : Devm} {stamp asked : Nat} {n : B256} (h : a.state = b.state) :
    approvalWord s a stamp asked n = approvalWord s b stamp asked n := by
  unfold approvalWord
  rw [planWord_state h]

theorem approvalDigest_state {a b : Devm} {asked : Nat} {n : B256} (h : a.state = b.state) :
    approvalDigest s a asked n = approvalDigest s b asked n := by
  unfold approvalDigest
  rw [approvalWord_state h, rowView_state h]

end Blanc.Lift.FlatSafeOwner.Sign
