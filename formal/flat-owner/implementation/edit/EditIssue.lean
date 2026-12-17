import FlatV.EditCalls
import FlatV.EnrollmentDecode

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/- A nonzero failure flag skips remaining tests and reaches the common revert. -/
private theorem done {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_24b5_c43 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  exact eqCheck_ne_zero h

private theorem needRights {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_2447_c42 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact done p

private theorem needHeight {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_2434_c41 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact needRights p

private theorem needEmpty {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_2419_c40 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact needHeight p

/-- The non-manager branch checks the empty flag, group, scope and both ISSUE and TX.
Validation of the proposed key is a separate call. -/
theorem issue {ptr rights scope : Nat} {empty : B256}
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (ne : cdw s 4 ≠ cdw s 36)
    (bound : ptr+192 < 2^256) (hr : rights < 256) (ha : scope < 2^160)
    (r : mword M (ptr+160) = Nat.toB256 rights) (a : mword M (ptr+64) = Nat.toB256 scope)
    (run : SFunc.Run prog s (St b (empty :: Nat.toB256 68 :: Nat.toB256 ptr :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_230c_c169 (.returned d)) :
    rights &&& 1 ≠ 0 ∨ (cdw s 4 / 2^64 = cdw s 36 / 2^64 ∧ empty ≠ 0 ∧ keyWord s 68 128 ≠ 0 ∧
      rights &&& 12 = 12 ∧ (scope = 0 ∨ keyWord s 68 64 = scope)) := by
  unfold mword at r a
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨eq,_,p⟩ | ⟨_,_,p⟩
  · onorm at eq
    rw [Nat.and_comm, and128, Nat.and_comm, and128] at eq
    omega
  ow at p
  obrto p with manage
  swap
  · onorm at manage
    rw [r] at manage
    onorm at manage
    left
    rw [Nat.and_comm] at manage
    omega
  ow at p
  obrto p with groups
  swap
  · exact (groups (needEmpty p)).elim
  ow at p
  obrto p with vacant
  swap
  · exact (vacant (needHeight p)).elim
  ow at p
  onorm at p
  obtain ⟨_,p,_⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
  ow at p
  obrto p with depth
  swap
  · exact (depth (needRights p)).elim
  ow at p
  obrto p with mask
  swap
  · exact (mask (done p)).elim
  right
  refine ⟨?_,eqCheck_eq_zero vacant,?_,?_,?_⟩
  · onorm at groups
    rw [mask64] at groups
    omega
  · onorm at depth
    rw [mask8] at depth
    simp only [keyWord,Nat.reduceAdd,Nat.reducePow,Nat.reduceMod]
    omega
  · onorm at mask
    simp only [read_snd,read_extend,r] at mask
    onorm at mask
    have small : 12 &&& rights ≤ rights := Nat.and_le_right
    rw [Nat.and_comm rights]
    omega
  ow at p
  obrto p with addrZero
  swap
  · onorm at addrZero
    simp only [read_snd,read_extend,a] at addrZero
    onorm at addrZero
    left
    rw [Nat.and_comm,and_160] at addrZero
    omega
  ow at p
  onorm at p
  obtain ⟨_,p,addrSize⟩ := enrollmentRead (k := 144) rfl enrollmentArg160 p
  ow at p
  obrto p with acc
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  have addr := eqCheck_ne_zero acc
  onorm at addr
  simp only [read_snd,read_extend,Nat.add_comm 64 ptr,a] at addr
  onorm at addr
  right
  rw [Nat.and_comm,and_160,Nat.and_comm,and_160] at addr
  simp only [keyWord,Nat.reduceAdd,Nat.reducePow,Nat.reduceMod] at addrSize ⊢
  omega

end Blanc.Lift.FlatSafeOwner.Edit
