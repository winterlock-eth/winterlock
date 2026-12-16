import FlatV.EditCalls
import FlatV.EnrollmentDecode

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256} {flag : B256}

private theorem needScope
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_23ae_c39 (.done (.returned d))) : flag = 0 := by
  ow at p
  obr p with enough
  exact eqCheck_ne_zero enough

private theorem needRights
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_2364_c38 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact needScope p

/-- Even a manager rotating its own row must hold ROTATE and preserve
the entire rights mask and account scope. -/
theorem rotation {ptr rights scope : Nat} {empty tag : B256}
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (eq : cdw s 4 = cdw s 36)
    (bound : ptr+192 < 2^256) (hr : rights < 256) (ha : scope < 2^160)
    (r : mword M (ptr+160) = Nat.toB256 rights) (a : mword M (ptr+64) = Nat.toB256 scope)
    (run : SFunc.Run prog s (St b (empty :: Nat.toB256 68 :: Nat.toB256 ptr ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_230c_c169 (.returned d)) :
    rights &&& 2 ≠ 0 ∧ keyWord s 68 160 = rights ∧ keyWord s 68 64 = scope := by
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨bad,_,p⟩
  · ow at p
    obrto p with rot
    swap
    · exact (rot (needRights p)).elim
    ow at p
    onorm at p
    obtain ⟨_,p,size⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
    ow at p
    obrto p with same
    swap
    · exact (same (needScope p)).elim
    ow at p
    onorm at p
    obtain ⟨_,p,scopeSize⟩ := enrollmentRead (k := 144) rfl enrollmentArg160 p
    have same := eqCheck_ne_zero (eqCheck_eq_zero same)
    ow at p
    obr p with sc
    have sc := eqCheck_ne_zero (eqCheck_eq_zero (eqCheck_ne_zero sc))
    have rot := eqCheck_eq_zero rot
    unfold mword at r a
    onorm at rot same sc
    simp only [Nat.add_comm 160 ptr,Nat.add_comm 64 ptr,read_snd,read_extend,r,a] at rot same sc
    onorm at rot same sc
    change rights < 2^8 at hr
    change rights &&& 2 ≠ 0 ∧ cdw s 228 = rights ∧ cdw s 132 = scope
    change cdw s 228 < 2^8 at size
    change cdw s 132 < 2^160 at scopeSize
    rw [Nat.and_comm, and_8,Nat.and_comm 255,and_8,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt size] at same
    rw [Nat.and_comm,and_160,Nat.and_comm _ (cdw s 132),and_160,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt scopeSize] at sc
    refine ⟨?_,toB256_eq_of_lt (by omega) (by omega) same.symm,
      toB256_eq_of_lt (by omega) (by omega) sc.symm⟩
    intro zero
    rw [Nat.and_comm,zero] at rot
    exact rot rfl
  onorm at bad
  rw [Nat.and_comm _ (cdw s 4), and128, Nat.mod_eq_of_lt hs, Nat.and_comm _ (cdw s 36),
    and128, Nat.mod_eq_of_lt ht,eq] at bad
  omega

end Blanc.Lift.FlatSafeOwner.Edit
