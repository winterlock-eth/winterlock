import FlatV.ResetAccept
import FlatV.EditHistoryRoot
import FlatV.EditFact

/-! After both verifies: the plan copied again for `_begin`, `historyRoot(signer)`,
`fact(Release, issuer.key.profile)` and `fact(Acceptance, next.profile)`. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The memory the facts step allocates: the plan copy, `historyRoot` and two facts. -/
def factsSpace : Nat := 128 + 4096 + 128 + 128

theorem facts {fb f1 f n E x y : Nat} {r : RowData} (fork : CoveredFork s.benvStat.fork)
    (hs : cdw s 4 < 2^128) (at1 : RowAt M fb f1 x y r) (lo : 128 ≤ fb) (le : f1 ≤ f)
    (room : Room M f (factsSpace + n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (acceptPos s) ::
      Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0881_c124 (.done (.returned d))) :
    factHash 3 r.id ≠ 0 ∧ factHash 4 (cdw s 100) ≠ 0 ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 ∧
    ∃ a m g fe, a.state = b.state ∧ a.logs = b.logs ∧ Room m fe n ∧ f + 128 ≤ fe ∧ fe ≤ f + factsSpace ∧
      Keeps M m f ∧ PlanAt m f s ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 6845 :: Nat.toB256 (factHash 4 (cdw s 100)) ::
        Nat.toB256 (factHash 3 r.id) :: Nat.toB256 r.stamp :: Nat.toB256 (historyOf s b (cdw s 4)) ::
        Nat.toB256 f :: Nat.toB256 2244 :: Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (acceptPos s) ::
        Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) m g)
        (SFunc.callNext 187 t_08c4_c124) (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,flo,hi⟩ := room
  unfold factsSpace at hi
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 123) (by decide) rfl p
  obtain ⟨m1,g1,rfl,r1,k1,plan,era,who⟩ := planCopy (n := 4096+(128+(128+n))) ⟨wf,fp,flo,by omega⟩ e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 95) (by decide) rfl p
  have log1 := Edit.silentCall (k := 95) (by decide) rfl e
  obtain ⟨a2,m2,g2,f2,sa2,_,rfl,r2,l2,u2,k2⟩ := historyRun (n := 128+(128+n)) fork (by omega) r1 e
  clear e
  have k12 : Keeps M m2 f := k1.thenKeep (fun i a h => k2 i a (by omega)) le_rfl
  have at2 := at1.keep lo (fun i a h => k12 i a (by omega))
  have pt := at2.ptr
  have st := at2.stamp
  have hid := at2.id
  unfold mword at pt st hid
  have xh := at2.hi
  have yh := at2.qhi
  ow at p
  mnorm [pt, st, hid] at p
  simp only [List.set] at p
  have wf2 := r2.wf
  have fp2 := r2.free
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 135) (by decide) rfl p
  obtain ⟨m3,g3,rfl,r3,k3,nz3⟩ := grant (n := 128+n)
    ⟨by mem_disch,by mem_simp; exact fp2,r2.low,r2.high⟩ e
  clear e
  ow at p
  onorm at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 135) (by decide) rfl p
  obtain ⟨m4,g4,rfl,r4,k4,nz4⟩ := grant (n := n) r3 e
  clear e
  ow at p
  refine ⟨nz3,nz4,era,who,a2,m4,_,f2+128+128,sa2,?_,r4,by omega,by unfold factsSpace; omega,?_,?_,p⟩
  · exact log1
  · have ke : Keeps m2 (((m2.extend (x + 32) 32).extend x 32).extend y 32) f2 :=
      fun i a h => by unfold mword; mem_simp
    have k34 : Keeps m2 m4 f2 := (ke.thenKeep k3 le_rfl).thenKeep k4 (by omega)
    exact k12.thenKeep k34 (by omega)
  · have ke : Keeps m2 (((m2.extend (x + 32) 32).extend x 32).extend y 32) f2 :=
      fun i a h => by unfold mword; mem_simp
    have k34 : Keeps m2 m4 f2 := (ke.thenKeep k3 le_rfl).thenKeep k4 (by omega)
    exact plan.keep flo (k2.thenKeep k34 (by omega))

end Blanc.Lift.FlatSafeOwner.Reset
