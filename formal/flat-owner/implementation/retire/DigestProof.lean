import FlatV.DigestMemory
import FlatV.RowLaw

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

/-- The target may be empty. Only its old epoch is needed. -/
def TargetEpoch (c : Codec) (s : Sevm) (b : Devm) (m : Agile.State) : Prop :=
  headEpoch.read (groupWords c (words s b) (cdw s 36)) =
    (m.ledger.current.base.book (cdw s 36)).epoch

theorem digest_law {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g)) :
    x.digest.toNat = modelHash s c m g := by
  obtain ⟨f,ptr,frame⟩ := x.read.result fork call.signer
  have room := frame.fields.2.2
  rw [← ptr] at room
  obtain ⟨_,_,_,run,stack⟩ := x.hash
  obtain ⟨result,_,_⟩ := digest_bytes (n := 192+(abiSpace+managerSpace)) fork room call.signer call.group run
  have same : sto x.row s.currentTarget = words s b :=
    funext (sto_of_stor (congrFun x.same) s.currentTarget)
  rw [stack,same] at result
  have corr := row_corresponds (s := s) (b := b) hash (rowId_actor s) rfl
  simp only [rep.credential,row,Option.map_some] at corr
  have plan : words s b 1 = c.plan m.ledger.current.base.era := by
    rw [← rep.plan]
    simp only [planHash,Field.read,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.reduceMul]
    exact (Nat.mod_eq_of_lt (sto_lt ..)).symm
  have ep : oldEpoch (words s b) (cdw s 36) = (m.ledger.current.base.book (cdw s 36)).epoch := by
    unfold TargetEpoch at target
    simp only [headEpoch,Field.read,groupWords,groups,hash,era,atOffset,Nat.mul_zero,Nat.pow_zero,
      Nat.div_one,Nat.reduceMul] at target
    exact target
  rw [(List.cons.inj result).1,plan,ep,corr.2.2.1,toNat_toB256']
  exact Nat.mod_eq_of_lt (B256.toNat_lt _)

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.digest_law
