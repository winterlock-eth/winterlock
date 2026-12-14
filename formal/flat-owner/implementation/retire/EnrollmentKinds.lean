import FlatV.EnrollmentDecode

/-! The two policy branches of the compiled enrollment helper. A successful
return also preserves the memory and stack underneath the argument. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G off : Nat} {tag : B256} {S : List B256}

/-- Words of the proposed key in calldata. Offsets wrap as in the EVM. -/
def keyWord (s : Sevm) (off field : Nat) := cdw s ((off + field) % 2^256)

def OneTimeEnrollment (s : Sevm) (off : Nat) : Prop :=
  0 < keyWord s off 128 ∧ keyWord s off 128 ≤ 64 ∧
  keyWord s off 160 = 8 ∧ 0 < keyWord s off 64 ∧ keyWord s off 64 < 2^160

def ReusableEnrollment (s : Sevm) (off : Nat) : Prop :=
  keyWord s off 128 = 0 ∧ keyWord s off 96 = 0 ∧
    (keyWord s off 160 &&& 33 ≠ 0 → keyWord s off 64 = 0)

/-- The final shared failure branch only permits a cleared error flag. -/
private theorem accepted {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_1e5d_c37 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  exact eqCheck_ne_zero h

private theorem needScope {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_1e2e_c36 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact accepted p

private theorem finishEnrollment {key : B256}
    (p : SFunc.RunCut prog s [] (St b (key :: tag :: S) M G) t_1e94_c38 (.done (.returned d))) :
    ∃ gas, d = St b S M gas := by
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

theorem enrollmentOneTime
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 off :: tag :: S) M G)
      t_1de0_c34 (.done (.returned d))) : OneTimeEnrollment s off ∧ ∃ gas, d = St b S M gas := by
  ow at p
  onorm at p
  obtain ⟨_,p,size⟩ := enrollmentRead (k := 106) rfl enrollmentArg8 p
  ow at p
  obrto p with height
  · ow at p
    onorm at p
    obtain ⟨_,p,_⟩ := enrollmentRead (k := 106) rfl enrollmentArg8 p
    ow at p
    obrto p with maxHeight
    · ow at p
      onorm at p
      obtain ⟨_,p,rightSize⟩ := enrollmentRead (k := 106) rfl enrollmentArg8 p
      ow at p
      obrto p with rights
      · ow at p
        onorm at p
        obtain ⟨_,p,scopeSize⟩ := enrollmentRead (k := 105) rfl enrollmentArg160 p
        ow at p
        obrto p with didReturn
        · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
        refine ⟨?_,finishEnrollment p⟩
        have scope := eqCheck_ne_zero didReturn
        onorm at height maxHeight rights scope
        unfold OneTimeEnrollment keyWord
        rw [Nat.and_comm,and_8] at height maxHeight rights
        rw [Nat.and_comm,and_160] at scope
        simp only [Nat.reducePow] at size rightSize scopeSize height maxHeight rights scope ⊢
        omega
      exact (rights (accepted p)).elim
    exact (maxHeight (needScope p)).elim
  ow at p
  obrto p with h
  · exact (height h).elim
  exact (height (needScope p)).elim

theorem enrollmentReusable
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 off :: tag :: S) M G)
      t_1e97_c34 (.done (.returned d))) : ReusableEnrollment s off ∧ ∃ gas, d = St b S M gas := by
  ow at p
  onorm at p
  obtain ⟨_,p,size⟩ := enrollmentRead (k := 106) rfl enrollmentArg8 p
  ow at p
  obrto p with height
  · ow at p
    onorm at p
    obtain ⟨_,p,startSize⟩ := enrollmentRead (k := 71) rfl enrollmentArg64 p
    ow at p
    obrto p with start
    · ow at p
      onorm at p
      obtain ⟨_,p,rightSize⟩ := enrollmentRead (k := 106) rfl enrollmentArg8 p
      ow at p
      onorm at height start
      rw [Nat.and_comm,and_8] at height
      rw [Nat.and_comm,and_64] at start
      simp only [Nat.reducePow] at size startSize height start
      unfold ReusableEnrollment keyWord
      simp only [Nat.reducePow]
      obrto p with rights
      · ow at p
        onorm at p
        obtain ⟨_,p,scopeSize⟩ := enrollmentRead (k := 105) rfl enrollmentArg160 p
        ow at p
        obrto p with scope
        · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
        refine ⟨⟨by omega,by omega,?_⟩,finishEnrollment p⟩
        intro _
        onorm at scope
        rw [Nat.and_comm,and_160] at scope
        simp only [Nat.reducePow] at scopeSize scope ⊢
        omega
      ow at p
      obrto p with didReturn
      · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
      refine ⟨⟨by omega,by omega,?_⟩,finishEnrollment p⟩
      intro priv
      onorm at rights
      rw [Nat.and_comm, and_8] at rights
      have small : cdw s ((off + 160) % 2^256) &&& 33 ≤ 33 := Nat.and_le_right
      simp only [Nat.reducePow] at rights small
      omega
    exact (start (accepted p)).elim
  ow at p
  obrto p with h
  · exact (height h).elim
  exact (height (accepted p)).elim

end Blanc.Lift.FlatSafeOwner
