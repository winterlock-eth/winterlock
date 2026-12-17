import FlatV.EnrollmentKinds

/-! `_valid(k)` (entry 171): the active profile check, the material and
rights checks, and the one-time flag read by `_oneTime`, then the policy
branch for that flag. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G off : Nat} {tag : B256} {S : List B256}

def EnrollmentKind (s : Sevm) (b : Devm) (off : Nat) : Prop :=
  let flag := oneTimeByte s b (keyWord s off 0)
  (flag ≠ 0 ∧ OneTimeEnrollment s off) ∨ (flag = 0 ∧ ReusableEnrollment s off)

/-- Conditions guaranteed by a successful return from the compiled _valid helper.
No conclusion here about which callers reach it or where they store the proposed key. -/
structure ValidEnrollment (s : Sevm) (b : Devm) (off : Nat) : Prop where
  active : Active s b (keyWord s off 0)
  material : keyWord s off 32 ≠ 0
  nonzero : 0 < keyWord s off 160
  rights : keyWord s off 160 ≤ 32
  kind : EnrollmentKind s b off

/-- Bytes `_valid` may allocate: `active` (768), then `_oneTime` of a
built-in profile (576). -/
def validSpace : Nat := 1344

theorem enrollment_valid_frame {f n : Nat}
    (space : Room M f (1344+n)) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_2644_c171 (.returned d)) :
    ValidEnrollment s b off ∧
      (∃ fe, Room d.memory fe n ∧ f ≤ fe ∧ fe ≤ f + 1344 ∧ Keeps M d.memory f) ∧
      d.getStor = b.getStor ∧ d.stack = S := by
  have hS := fork.shanghaiOnwards
  have key0 : keyWord s off 0 =
      cdw s (off % 115792089237316195423570985008687907853269984665640564039457584007913129639936) := by
    simp only [keyWord, Nat.add_zero, Nat.reducePow]
  have p := run.cut
  ow at p
  onorm at p
  obtain ⟨_,_,e,p⟩ := enter (k := 83) (by decide) rfl p
  obtain ⟨a1,m1,g1,fe1,sa1,rfl,r1,lo1,hi1,k1⟩ := activeRun (n := 576 + n) fork (cdw_lt _ _)
    (by rw [show 768 + (576 + n) = 1344 + n by omega]; exact space) e
  clear e
  ow at p
  obrto p with active
  · ow at p
    obrto p with material
    · ow at p
      onorm at p
      obtain ⟨_,p,size⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
      ow at p
      obrto p with nonzero
      · ow at p
        onorm at p
        obtain ⟨_,p,_⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
        ow at p
        rcases ric_branch p with ⟨maxRight,_,p⟩ | ⟨maxRight,_,p⟩
        · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
        ow at p
        obtain ⟨_,_,e,p⟩ := callRet rfl p
        dsimp only at e
        onorm at e
        obtain ⟨a2,m2,g2,fe2,sa2,rfl,r2,lo2,hi2,k2⟩ := oneTimeRun (n := n) fork (cdw_lt _ _) r1 e
        clear e
        ow at p
        onorm at active material nonzero maxRight
        simp only [mask8] at nonzero maxRight
        rw [← key0] at active p
        have ob := oneTimeByte_state (s := s) sa1 (keyWord s off 0)
        have obl := oneTimeByte_lt s b (keyWord s off 0)
        rw [ob] at p
        have facts : keyWord s off 32 ≠ 0 ∧ 0 < keyWord s off 160 ∧ keyWord s off 160 ≤ 32 := by
          unfold keyWord
          simp only [Nat.reducePow] at size material nonzero maxRight ⊢
          omega
        have frame : ∃ fe, Room m2 fe n ∧ f ≤ fe ∧ fe ≤ f + 1344 ∧ Keeps M m2 f :=
          ⟨fe2,r2,by omega,by omega,k1.thenKeep k2 lo1⟩
        rcases ric_branch p with ⟨ot,_,p⟩ | ⟨ot,_,p⟩
        · obtain ⟨kind,gas,rfl⟩ := enrollmentOneTime p
          have flag : oneTimeByte s b (keyWord s off 0) ≠ 0 := by
            intro h0
            rw [h0] at ot
            exact absurd ot (by decide)
          exact ⟨⟨active,facts.1,facts.2.1,facts.2.2,Or.inl ⟨flag,kind⟩⟩,frame,
            fromState (sa2.trans sa1),rfl⟩
        · obtain ⟨kind,gas,rfl⟩ := enrollmentReusable p
          have flag : oneTimeByte s b (keyWord s off 0) = 0 := by
            have z := (toB256_eq_zero_iff _).mp (eqCheck_ne_zero ot)
            omega
          exact ⟨⟨active,facts.1,facts.2.1,facts.2.2,Or.inr ⟨flag,kind⟩⟩,frame,
            fromState (sa2.trans sa1),rfl⟩
      exact (nonzero (need47 p)).elim
    exact (material (need46 p)).elim
  exact (active (need45 p)).elim

theorem enrollment_valid {n : Nat}
    (space : Space M (1344+n)) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_2644_c171 (.returned d)) :
    ValidEnrollment s b off := by
  obtain ⟨f,room⟩ := space
  exact (enrollment_valid_frame room fork run).1

/-- Both privileged roles (MANAGE or RECOVER) force a reusable, unscoped key. -/
theorem ValidEnrollment.privileged (v : ValidEnrollment s b off)
    (privilege : keyWord s off 160 &&& 33 ≠ 0) :
    oneTimeByte s b (keyWord s off 0) = 0 ∧ keyWord s off 128 = 0 ∧
    keyWord s off 96 = 0 ∧ keyWord s off 64 = 0 := by
  rcases v.kind with ⟨_,_,_,tx,_⟩ | ⟨byte,height,start,scope⟩
  · rw [tx] at privilege
    exact (privilege rfl).elim
  exact ⟨byte,height,start,scope privilege⟩

theorem ValidEnrollment.manager (v : ValidEnrollment s b off)
    (manage : keyWord s off 160 &&& 1 ≠ 0) :
    oneTimeByte s b (keyWord s off 0) = 0 ∧ keyWord s off 64 = 0 := by
  have priv : keyWord s off 160 &&& 33 ≠ 0 := by
    intro h
    apply manage
    rw [show (1 : Nat) = 33 &&& 1 from rfl, ← Nat.and_assoc,h]
    rfl
  obtain ⟨byte,_,_,scope⟩ := v.privileged priv
  exact ⟨byte,scope⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.enrollment_valid_frame
#print axioms Blanc.Lift.FlatSafeOwner.ValidEnrollment.manager
