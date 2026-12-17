import FlatV.EditChecks
import FlatV.EditCopy
import FlatV.EditFact

/-! The installing branch of `edit` up to the join with `_install`'s call (entry 22):
`_valid(next)`, and for a reusable key (height 0) the possession proof over the same deadline
and `Registration.fact(Possession, next.profile)`; a one-time key needs an empty possession proof. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {a b d : Devm} {M : Mem} {G n : Nat} {tag : B256} {S : List B256}

/-- The third data word of `Installed`: the possession fact for a reusable key, else 0. -/
def acceptance (s : Sevm) : Nat :=
  if keyWord s 68 128 = 0 then factHash 2 (keyWord s 68 0) else 0

/-- The possession check: on a state `row` after the grant check (same storage, nonempty code
kept), the verifier accepted the possession digest (role 1, the grant's deadline) for the
proposed key copied to `K`, over the possession proof slice. -/
def Possession (s : Sevm) (b : Devm) : Prop :=
  ∃ (row : Devm) (m : Mem) (K : Nat), Alike row b ∧ 128 ≤ K ∧ KeyAt s m K 68 ∧
    VerifiedAt s row m K (editHash s row 1 (grantDeadline s)) 0 (slicePtr s 292) (sliceLen s 292)

theorem untilJoin {f : Nat} {empty x : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (1344 + (192 + (editDigestSpace + (verifySpace + (128 + n))))))
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (nz : cdw s 68 ≠ 0) (al : Alike a b)
    (p : SFunc.RunCut prog s [] (St a (empty :: x :: Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
      Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_10f1_c87 (.done (.returned d))) :
    ValidEnrollment s a 68 ∧ keyWord s 68 128 < 2^8 ∧
    (if keyWord s 68 128 = 0 then Possession s b ∧ factHash 2 (keyWord s 68 0) ≠ 0 else sliceLen s 292 = 0) ∧
    ∃ c m g fe, Alike c b ∧ c.logs = a.logs ∧ Room m fe n ∧ f ≤ fe ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 (acceptance s) :: empty :: x :: Nat.toB256 (cdw s 324) ::
        sliceLen s 292 :: slicePtr s 292 :: Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: tag :: S) m g) t_139d_c22 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨_,_,p⟩
  · onorm at zero
    have := cdw_lt s 68
    simp only [Nat.reducePow] at this zero
    omega
  ow at p
  obtain ⟨_,w1,e,p⟩ := call (k := 171) (by decide) rfl p
  have log1 := silentCall (k := 171) (by decide) rfl e
  have sa1 := valid_state e
  obtain ⟨valid,⟨f1,r1,l1,u1,k1⟩,_,stk⟩ := enrollment_valid_frame (n := 192 + (editDigestSpace + (verifySpace + (128 + n))))
    ⟨wf,fp,lo,by omega⟩ fork e
  clear e
  rw [St.self stk rfl] at p
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 145) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,hh⟩ := enrollmentArg8 e
  clear e
  have h196 : cdw s (196 % 2^256) = keyWord s 68 128 := rfl
  rw [h196] at hh p
  have wf1 := r1.wf
  have fp1 := r1.free
  have h255 : 255 &&& keyWord s 68 128 = keyWord s 68 128 := by
    rw [Nat.and_comm, and_8, Nat.mod_eq_of_lt hh]
  ow at p
  rcases ric_branch p with ⟨hz,_,p⟩ | ⟨hnz,_,p⟩
  · onorm at hz
    rw [h255] at hz
    have h0 : keyWord s 68 128 = 0 := by simp only [Nat.reducePow] at hh; omega
    ow at p
    obtain ⟨_,_,e,p⟩ := call (k := 132) (by decide) rfl p
    onorm at e
    obtain ⟨m2,_,rfl,fits,key⟩ := copy (n := editDigestSpace + (verifySpace + (128 + n))) fp1 e
    clear e
    obtain ⟨kat,r2,k2⟩ := key r1
    have wf2 := r2.wf
    have fp2 := r2.free
    ow at p
    obtain ⟨_,_,e,p⟩ := call (k := 88) (by decide) rfl p
    onorm at e
    obtain ⟨_,rfl,_⟩ := deadlineArg e
    clear e
    ow at p
    obtain ⟨_,_,e,p⟩ := call (k := 80) (by decide) rfl p
    have log3 := silentCall (k := 80) (by decide) rfl e
    obtain ⟨a4,m4,_,f4,sa4,rfl,r4,l4,u4,k4⟩ := edit_digest_bytes (n := verifySpace + (128+n)) fork hs ht
      (by decide) r2 e
    clear e
    ow at p
    obtain ⟨_,_,e,p⟩ := call (k := 122) (by decide) rfl p
    have log4 := silentCall (k := 122) (by decide) rfl e
    onorm at e
    obtain ⟨ver,a5,m5,g5,f5,st5,code5,rfl,r5,l5,k5⟩ := verifyAtRun (y := f1) fork (by omega) (by omega) r4 e
    clear e
    ow at p
    obtain ⟨_,_,e,p⟩ := call (k := 135) (by decide) rfl p
    onorm at e
    obtain ⟨m6,_,rfl,r6,k6,fnz⟩ := grant (n := n) r5 e
    clear e
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    simp only [List.set] at p
    have acc : acceptance s = factHash 2 (cdw s 68) := by
      unfold acceptance
      rw [ite_eq_left h0]
      rfl
    have al4 : Alike a4 b := al.trans (Alike.of_state (sa4.trans sa1))
    refine ⟨valid, hh, ?_, a5, m6, _, f5+128, al4.trans ⟨st5, code5⟩, ?_, r6, by omega,
      ((k1.thenKeep k2 l1).thenKeep ((k4.thenKeep k5 (by omega)).thenKeep k6 (by omega)) (by omega)), by
        rw [acc]; exact p⟩
    · rw [ite_eq_left h0]
      refine ⟨⟨a4, m4, f1, al4, by omega, kat.transport k4 (by omega) le_rfl, ?_⟩, fnz⟩
      rw [editHash_state sa4]
      exact ver
    · have e5 : a5.logs = a4.logs := log4
      have e4 : a4.logs = w1.logs := log3
      rw [e5, e4, log1]
  · onorm at hnz
    rw [h255] at hnz
    have h0 : keyWord s 68 128 ≠ 0 := by
      intro z
      rw [z] at hnz
      exact hnz rfl
    ow at p
    obrto p with plen
    · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
    have acc : acceptance s = 0 := by
      unfold acceptance
      rw [ite_eq_right h0]
    refine ⟨valid, hh, ?_, w1, w1.memory, _, f1, al.trans (Alike.of_state sa1), log1, ⟨r1.wf, r1.free, r1.low, by have := r1.high; omega⟩,
      l1, k1, by rw [acc]; exact p⟩
    rw [ite_eq_right h0]
    exact eqCheck_ne_zero plen

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.untilJoin
