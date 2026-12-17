import FlatV.RowLaw

/-! The retirement digest the bytecode computes, read in the model: the plan, the
issuer's registration stamp, the target's pre-state epoch and the signed deadline. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

/-- `retireDigest(signer, group, deadline)` for the call's signer and group:
`keccak(domain(plan) || 3 || signer || stamp || keccak(group || epoch || deadline))`. -/
def retirementHash (s : Sevm) (plan stamp epoch deadline : Nat) : Nat :=
  statementWord s plan 3 (cdw s 4) stamp
    (Hk (be 32 (cdw s 36 % 2^64) ++ be 32 (epoch % 2^64) ++ be 32 (deadline % 2^64)))

/-- The digest of the model's retirement request with the given deadline. -/
def modelHash (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) (deadline : Nat) :=
  retirementHash s (c.plan m.ledger.current.base.era) (c.stamp m.ledger (actor s) g)
    (m.ledger.current.base.book (cdw s 36)).epoch deadline

/-- The target may be empty. Only its old epoch is needed. -/
def TargetEpoch (c : Codec) (s : Sevm) (b : Devm) (m : Agile.State) : Prop :=
  headEpoch.read (groupWords c (words s b) (cdw s 36)) =
    (m.ledger.current.base.book (cdw s 36)).epoch

theorem rawRow_stamp_lt (s : Sevm) (b : Devm) (z : Nat) : (rawRow s b z).stamp < 2^256 := by
  unfold rawRow
  dsimp only
  split
  · split
    · exact (by decide : (0:Nat) < 2^256)
    · exact Hk_lt _
  · exact sto_lt ..

theorem rowView_stamp_lt (s : Sevm) (b : Devm) (z : Nat) : (rowView s b z).stamp < 2^256 := by
  unfold rowView
  dsimp only
  split
  · exact rawRow_stamp_lt s b z
  · exact (by decide : (0:Nat) < 2^256)

theorem digest_law {k : Credential} {g : Local.Group} (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (signer : cdw s 4 < 2^128)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g)) (deadline : Nat) :
    retireDigestWord s b (cdw s 4) (cdw s 36) deadline = modelHash s c m g deadline := by
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl signer
  dsimp only at corr
  simp only [rep.credential,row,Option.map_some] at corr
  have plan : planWord s b % 2^256 = c.plan m.ledger.current.base.era := by
    rw [← rep.plan]
    unfold planWord planOf
    by_cases z : sto b s.currentTarget 0 % 2^64 = 0
    · have z' : era.read (words s b) = 0 := by
        simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
        exact z
      rw [ite_eq_left z, ite_eq_left z', genesis.key, Nat.mod_eq_of_lt (by unfold genesisPlanOf; exact Hk_lt _)]
      exact genesis.plan.symm
    · have z' : ¬ era.read (words s b) = 0 := by
        simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
        exact z
      rw [ite_eq_right z, ite_eq_right z']
      simp only [planHash, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  have stamp : (rowView s b (cdw s 4)).stamp % 2^256 = c.stamp m.ledger (actor s) g := by
    rw [Nat.mod_eq_of_lt (rowView_stamp_lt s b _)]
    exact corr.2.2.1
  have epoch : (headWords (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget))
      (cdw s 36)).epoch = (m.ledger.current.base.book (cdw s 36)).epoch := by
    rw [headWords_epoch, ← target]
    have hera : eraOf (sto b s.currentTarget) = eraWord (sto b s.currentTarget) := eraOf_words s b
    simp only [headEpoch, Field.read, groupWords, groups, hash, words, Nat.mul_zero,
      Nat.pow_zero, Nat.div_one, Nat.reduceMul, hera]
    rw [show atSlot (sto b s.currentTarget) _ 1 = _ from atOffset s b _ 1]
    rfl
  unfold retireDigestWord retireBody modelHash retirementHash
  dsimp only
  rw [plan, stamp, epoch]

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.digest_law
