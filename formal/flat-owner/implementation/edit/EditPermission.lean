import FlatV.EditRows
import FlatV.EditRotation
import FlatV.EditIssue

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

/-- The permission check uses the live issuer and the target's pre-edit stamp.
A zero stamp is the contract's emptiness test. -/
def Allowed (s : Sevm) (b : Devm) : Prop :=
  let issuer := lookup s b 4
  if cdw s 4 = cdw s 36 then
    issuer.rights &&& 2 ≠ 0 ∧ keyWord s 68 160 = issuer.rights ∧ keyWord s 68 64 = issuer.scope
  else
    issuer.rights &&& 1 ≠ 0 ∨
    (cdw s 4 / 2^64 = cdw s 36 / 2^64 ∧ (lookup s b 36).stamp = 0 ∧ keyWord s 68 128 ≠ 0 ∧
      issuer.rights &&& 12 = 12 ∧ (issuer.scope = 0 ∨ keyWord s 68 64 = issuer.scope))

private theorem widths (s : Sevm) (b : Devm) (offset : Nat) :
    (lookup s b offset).rights < 256 ∧ (lookup s b offset).scope < 2^160 ∧
      (lookup s b offset).stamp < 2^256 := by
  simp only [lookup,lookupData]
  split_ifs
  · exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),sto_lt ..⟩
  all_goals exact ⟨by decide,by decide,by decide⟩

theorem edit_permission (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) : Allowed s b := by
  obtain ⟨base,_,_,_,_,_,init,_,hs,ht,_,start,body⟩ := dispatch image fresh sel run
  obtain ⟨guard,_⟩ := rows (n := 0) fork hs ht ⟨_,start _ (by decide)⟩ body
  have same : sto base s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun init) s.currentTarget)
  have read (off : Nat) : lookup s base off = lookup s b off := by unfold lookup; rw [same]
  simp only [checkRun,read] at guard
  obtain ⟨_,_,_,_,_,_,_,bound,r,a,h⟩ := guard
  obtain ⟨hr,ha,_⟩ := widths s b 4
  unfold Allowed
  split_ifs with eq
  · exact rotation hs ht eq bound hr ha r a h
  rcases issue hs ht eq bound hr ha r a h with manage | ⟨group,empty,tree,tx,scope⟩
  · exact .inl manage
  refine .inr ⟨group,?_,tree,tx,scope⟩
  have zero := eqCheck_ne_zero empty
  rwa [toB256_eq_zero_iff,Nat.mod_eq_of_lt (widths s b 36).2.2] at zero

end Blanc.Lift.FlatSafeOwner.Edit
