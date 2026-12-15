import FlatV.EnrollmentKinds

/-! Compose the active profile check with the actual one-time byte read by
the compiled enrollment helper. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G off : Nat} {tag : B256} {S : List B256}

/-- The one-time flag in the enrolled profile's packed storage word. -/
def oneTimeByte (s : Sevm) (b : Devm) (id : Nat) : Nat :=
  sto b s.currentTarget (mapSlot id 4 + 5) % 2^8

def EnrollmentKind (s : Sevm) (b : Devm) (off : Nat) : Prop :=
  let flag := oneTimeByte s b (keyWord s off 0)
  (flag ≠ 0 ∧ OneTimeEnrollment s off) ∨ (flag = 0 ∧ ReusableEnrollment s off)

private theorem sloadStorage {k : B256} :
    (St (afterSload s b k) S M G).getStor = b.getStor :=
  funext (afterSload_getStor s b k)

private theorem enrollmentKind {f n : Nat} (space : Room M f n) (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 off :: tag :: S) M G)
      t_1e9c_c35 (.done (.returned d))) :
    EnrollmentKind s b off ∧ (Room d.memory f n ∧ Keeps M d.memory f) ∧
       d.getStor = b.getStor ∧ d.stack = S := by
  have hS := fork.shanghaiOnwards
  ow at p
  okec at p
  ow at p
  rcases ric_branch p with ⟨byte,_,p⟩ | ⟨byte,_,p⟩
  all_goals
    onorm at byte p
    simp only [scratch] at byte
    rw [Nat.and_comm, and_8,Nat.add_comm 5] at byte
  case' inl =>
    obtain ⟨kind,_,rfl⟩ := enrollmentOneTime p
    refine ⟨.inl ⟨?_,kind⟩,?_,sloadStorage,rfl⟩
  case' inr =>
    obtain ⟨kind,_,rfl⟩ := enrollmentReusable p
    refine ⟨.inr ⟨?_,kind⟩,?_,sloadStorage,rfl⟩
  all_goals
    first
    | unfold oneTimeByte keyWord
      simp only [Nat.add_zero,Nat.reducePow] at byte ⊢
      omega
    | obtain ⟨wf,fp,lo,hi⟩ := space
      rw [St.memory]
      refine ⟨⟨by mem_disch,?_,lo,hi⟩,?_⟩
      · mem_simp
        exact fp
      intro i l u
      unfold mword
      mem_simp

private theorem needMax {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_1e48_c34 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  ow at p
  obr p with ok
  exact eqCheck_ne_zero ok

private theorem needRights {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_1e2d_c33 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact needMax p

/-- Conditions guaranteed by a successful return from the compiled _valid helper.
No conclusion here about which callers reach it or where they store the proposed key. -/
structure ValidEnrollment (s : Sevm) (b : Devm) (off : Nat) : Prop where
  active : Active s b (keyWord s off 0)
  material : keyWord s off 32 ≠ 0
  nonzero : 0 < keyWord s off 160
  rights : keyWord s off 160 ≤ 32
  kind : EnrollmentKind s b off

theorem enrollment_valid_frame {f n : Nat}
    (space : Room M f (192+n)) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_1e15_c125 (.returned d)) :
    ValidEnrollment s b off ∧ (Room d.memory (f+192) n ∧ Keeps M d.memory f) ∧
       d.getStor = b.getStor ∧ d.stack = S := by
  have p := run.cut
  ow at p
  obtain ⟨after,Y,_,hs,len,⟨gas,act⟩,st,p⟩ := capture (k := 56) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 1 at len
  obtain ⟨flag,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obrto p with active
  · ow at p
    obrto p with material
    · ow at p
      onorm at p
      obtain ⟨_,p,size⟩ := enrollmentRead (k := 107) rfl enrollmentArg8 p
      ow at p
      obrto p with nonzero
      · ow at p
        onorm at p
        obtain ⟨_,p,_⟩ := enrollmentRead (k := 107) rfl enrollmentArg8 p
        ow at p
        obr p with maxRight
        onorm at act
        obtain ⟨gate,left,keep⟩ := active_frame (id := keyWord s off 0) space fork act
          ⟨flag,_,st,eqCheck_eq_zero active⟩
        obtain ⟨kind,⟨remaining,last⟩,storage,stack⟩ := enrollmentKind left fork p
        refine ⟨?_,⟨remaining,keep.thenKeep last (by omega)⟩,storage.trans hs,stack⟩
        unfold EnrollmentKind oneTimeByte at kind
        rw [sto_of_stor (congrFun hs)] at kind
        onorm at material nonzero maxRight
        rw [Nat.and_comm, and_8] at nonzero maxRight
        refine ⟨gate,?_,?_,?_,kind⟩ <;> unfold keyWord <;>
          simp only [Nat.reducePow] at size material nonzero maxRight ⊢ <;> omega
      ow at p
      obr p with failed
      exact (nonzero (eqCheck_ne_zero failed)).elim
    exact (material (needMax p)).elim
  exact (active (needRights p)).elim

theorem enrollment_valid {n : Nat}
    (space : Space M (192+n)) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: tag :: S) M G) t_1e15_c125 (.returned d)) :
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
