import FlatV.ResetFront
import FlatV.RetireDecode

/-! The plan copied into memory (`Plan calldata next` read as `Plan memory`, entry 123)
and the successor's root key `_root(next)` built from it. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The plan's four words at `P`: era, manager row, profile, material. -/
structure PlanAt (m : Mem) (P : Nat) (s : Sevm) : Prop where
  era : mword m P = Nat.toB256 (cdw s 36)
  row : mword m (P+32) = Nat.toB256 (cdw s 68)
  profile : mword m (P+64) = Nat.toB256 (cdw s 100)
  material : mword m (P+96) = Nat.toB256 (cdw s 132)

theorem PlanAt.keep {m m' : Mem} {P : Nat} (h : PlanAt m P s) (lo : 128 ≤ P) (k : Keeps m m' (P+128)) :
    PlanAt m' P s :=
  ⟨by rw [k P lo (by omega)]; exact h.era, by rw [k (P+32) (by omega) (by omega)]; exact h.row,
   by rw [k (P+64) (by omega) (by omega)]; exact h.profile,
   by rw [k (P+96) (by omega) (by omega)]; exact h.material⟩

/-- `abi.decode` of the plan into fresh memory: the era fits 64 bits and the row 128. -/
theorem planCopy {f n : Nat} {e : B256} (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 36 :: e :: tag :: S) M G) t_446b_c123 (.returned d)) :
    ∃ m g, d = St b (Nat.toB256 f :: S) m g ∧ Room m (f+128) n ∧ Keeps M m f ∧ PlanAt m f s ∧
      cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with enough
  ow at p
  freeptr fp at p
  obr p with alloc
  ow at p
  obtain ⟨_,_,a,p⟩ := Edit.call (k := 163) (by decide) rfl p
  obtain ⟨_,rfl,era⟩ := arg64 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := Edit.call (k := 160) (by decide) rfl p
  obtain ⟨_,rfl,who⟩ := arg128 a
  ow at p
  onorm at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  have era' : cdw s 36 < 2^64 := by simpa using era
  have who' : cdw s 68 < 2^128 := by simpa using who
  refine ⟨_,g,St.congrStack ?_,⟨by mem_disch,by mem_simp,by omega,by omega⟩,
    fun i a h => by unfold mword; mem_simp,⟨?_,?_,?_,?_⟩,era',who'⟩
  · simp only [List.set]
  all_goals unfold mword; mem_simp; done

/-- The successor's root key at `K`: the plan's profile and material, no scope, start or
height, and rights MANAGER | MEMBER (3). -/
structure RootAt (m : Mem) (K : Nat) (s : Sevm) : Prop where
  id : mword m K = Nat.toB256 (cdw s 100)
  material : mword m (K+32) = Nat.toB256 (cdw s 132)
  scope : mword m (K+64) = Nat.toB256 0
  start : mword m (K+96) = Nat.toB256 0
  height : mword m (K+128) = Nat.toB256 0
  rights : mword m (K+160) = Nat.toB256 3

theorem RootAt.keep {m m' : Mem} {K : Nat} (h : RootAt m K s) (lo : 128 ≤ K) (k : Keeps m m' (K+192)) :
    RootAt m' K s :=
  ⟨by rw [k K lo (by omega)]; exact h.id, by rw [k (K+32) (by omega) (by omega)]; exact h.material,
   by rw [k (K+64) (by omega) (by omega)]; exact h.scope,
   by rw [k (K+96) (by omega) (by omega)]; exact h.start,
   by rw [k (K+128) (by omega) (by omega)]; exact h.height,
   by rw [k (K+160) (by omega) (by omega)]; exact h.rights⟩

/-- From the release's end to the acceptance: the plan copy, a zeroed key, `_root(next)`
and the jump into entry 124. -/
theorem root {f n E x : Nat} (room : Room M f (512+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (acceptPos s) ::
      Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_07ef_c8 (.done (.returned d))) :
    ∃ m g, Room m (f+512) n ∧ Keeps M m f ∧ PlanAt m f s ∧ RootAt m (f+320) s ∧
      cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 (f+320) :: Nat.toB256 2177 :: Nat.toB256 E :: Nat.toB256 x ::
        Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) ::
        tag :: S) m g) t_086d_c124 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 123) (by decide) rfl p
  obtain ⟨m1,g1,rfl,r1,k1,plan,era,who⟩ := planCopy (n := 384+n) ⟨wf,fp,lo,by omega⟩ e
  clear e
  have wf1 := r1.wf
  have fp1 := r1.free
  have pe := plan.era
  have pr := plan.row
  have pp := plan.profile
  have pm := plan.material
  unfold mword at pe pr pp pm
  ow at p
  freeptr fp1 at p
  mnorm [pp, pm] at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  rw [Nat.add_comm 64 f, Nat.add_comm 96 f] at p
  simp only [pp, pm, List.set] at p
  refine ⟨_,_,⟨by mem_disch,by mem_simp,by omega,by omega⟩,
    k1.thenKeep (fun i a h => by unfold mword; mem_simp) le_rfl,
    plan.keep lo (fun i a h => by unfold mword; mem_simp),⟨?_,?_,?_,?_,?_,?_⟩,era,who,p⟩
  all_goals unfold mword; mem_simp; done

end Blanc.Lift.FlatSafeOwner.Reset
