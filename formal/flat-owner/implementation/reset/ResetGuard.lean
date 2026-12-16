import Flat.Reconcile.Bounded
import FlatV.ResetIssuer

/-! `reset` from `era()` to the release's digest: the era rule (a later era, at most
2^32 eras on and below 2^64), a nonzero successor material, a reusable successor profile
(`_oneTime`, entry 120) and new material or profile. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The word `_oneTime(id)` returns: a built-in profile's flag, else the stored flag
byte (Solidity reads the bool as the low byte). -/
def oneTimeRaw (w : Nat → Nat) (id : Nat) : Nat :=
  if Flat.Storage.builtinCode id ≠ 0 then
    (if (Flat.Storage.builtinProfile (Flat.Storage.builtinCode id)).oneTime then 1 else 0)
  else w (mapSlot id 4 + 5) % 256

theorem oneTimeRaw_zero (w : Nat → Nat) (id : Nat) :
    oneTimeRaw w id = 0 ↔ (profileWord w id).oneTime = false := by
  unfold oneTimeRaw profileWord tableAt
  split
  · split <;> simp_all
  · simp

theorem oneTimeRaw_lt (w : Nat → Nat) (id : Nat) : oneTimeRaw w id < 256 := by
  unfold oneTimeRaw
  split
  · split <;> decide
  · exact Nat.mod_lt _ (by decide)

/-- `_oneTime(id)` (entry 120): `Profiles.builtin(id)`, then the built-in descriptor's
flag (allocating it) or the table's flag byte. -/
theorem oneTimeRun {id f n : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256)
    (room : Room M f (576+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1a1e_c120 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧ a.logs = b.logs ∧
      d = St a (Nat.toB256 (oneTimeRaw (sto b s.currentTarget) id) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 576 ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 138) (by decide) rfl p
  obtain ⟨_,rfl⟩ := builtinRun e
  clear e
  have cl := Flat.Storage.builtinCode_lt (id % 2^256)
  rw [Nat.mod_eq_of_lt hid] at cl
  rw [Nat.mod_eq_of_lt hid] at p
  ow at p
  rcases ric_branch p with ⟨h,_,p⟩ | ⟨h,_,p⟩
  · -- table profile
    onorm at h
    ow at p
    okec at p
    ow at p
    onorm at p
    simp only [scratch] at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at eq
    cases eq
    have code : Flat.Storage.builtinCode id = 0 := by
      rw [Nat.and_comm, and_8] at h
      omega
    refine ⟨_,_,gas,f,loadState _ _ _,afterSload_logs ..,St.congrStack ?_,⟨by mem_disch,by mem_simp; exact fp,lo,by omega⟩,le_rfl,
      by omega,fun i a h => by unfold mword; mem_simp⟩
    simp only [List.set, oneTimeRaw, code, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [Nat.and_comm, and_8, Nat.add_comm 5]
    rfl
  · -- built-in profile
    onorm at h
    have code : Flat.Storage.builtinCode id ≠ 0 := by
      rw [Nat.and_comm, and_8] at h
      omega
    ow at p
    obtain ⟨_,_,e,p⟩ := Edit.call (k := 186) (by decide) rfl p
    obtain ⟨m,g,r,k,at_,rfl⟩ := builtinProfileRun (n := n) (by omega) ⟨wf,fp,lo,by omega⟩ e
    clear e
    have ot := at_.oneTime
    unfold mword at ot
    rw [Nat.add_comm (f+384) 160] at ot
    ow at p
    mnorm [ot] at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    have wfm := r.wf
    have fpm := r.free
    refine ⟨_,_,gas,f+576,rfl,rfl,St.congrStack ?_,⟨by mem_disch,by mem_simp; exact fpm,r.low,
      by have := r.high; omega⟩,by omega,le_rfl,k.thenKeep (fun i a h => by unfold mword; mem_simp) le_rfl⟩
    simp only [List.set, oneTimeRaw, ne_eq, code, not_false_eq_true, ↓reduceIte]

/-- Every key material `rowAt` returns fits a word. -/
theorem material_lt (s : Sevm) (b : Devm) (z : Nat) : (rowView s b z).material < 2^256 := by
  unfold rowView rawRow
  dsimp only
  split <;> (try split) <;> (try split) <;> simp only [blank, genesisData, loadData]
  all_goals first
    | decide
    | exact sto_lt ..
    | exact genesisMaterial_lt s b

/-- What `reset` checked about its arguments before the release's digest. -/
structure Guarded (s : Sevm) (b : Devm) : Prop where
  step : Flat.Reconcile.Bounded.Step (eraWord (sto b s.currentTarget)) (cdw s 36)
  material : cdw s 132 ≠ 0
  reusable : (profileWord (sto b s.currentTarget) (cdw s 100)).oneTime = false
  distinct : (rowView s b (cdw s 4)).id ≠ cdw s 100 ∨ (rowView s b (cdw s 4)).material ≠ cdw s 132

theorem Guarded.state {a : Devm} (h : a.state = b.state) : Guarded s a ↔ Guarded s b := by
  constructor <;> intro g <;>
    exact ⟨by simpa only [sto_state h] using g.step,g.material,by simpa only [sto_state h] using g.reusable,
      by simpa only [rowView_state h] using g.distinct⟩

theorem guard {f f1 fe n x y : Nat} (fork : CoveredFork s.benvStat.fork)
    (at1 : RowAt M f f1 x y (rowView s b (cdw s 4))) (lo : 128 ≤ f) (le : f1 ≤ fe)
    (room : Room M fe (576+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 x :: Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) ::
      Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_06c8_c109 (.done (.returned d))) :
    Guarded s b ∧
    ∃ a m g fe', a.state = b.state ∧ a.logs = b.logs ∧ RowAt m f f1 x y (rowView s b (cdw s 4)) ∧
      Room m fe' n ∧ fe ≤ fe' ∧ fe' ≤ fe + 576 ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 (eraWord (sto b s.currentTarget)) :: Nat.toB256 x ::
        Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S)
        m g) t_07c8_c8 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  have ep := eraWord_pos (sto b s.currentTarget)
  obtain ⟨wf,fp,flo,hi⟩ := room
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 112) (by decide) rfl p
  obtain ⟨a1,_,sa1,rfl⟩ := eraRun fork e
  have log1 := silentCall (k := 112) (by decide) rfl e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,nlt⟩ := deadlineArg e
  clear e
  ow at p
  onorm at p
  obrto p with later
  · -- next.era > era(): the distance check
    ow at p
    obtain ⟨_,_,e,p⟩ := Edit.call (k := 88) (by decide) rfl p
    onorm at e
    obtain ⟨_,rfl,_⟩ := deadlineArg e
    clear e
    ow at p
    onorm at p
    obr p with ok
    onorm at later ok
    have n64 : cdw s 36 < 2^64 := by simpa using nlt
    rw [mask64, Nat.mod_eq_of_lt n64] at later
    have adv : eraWord (sto b s.currentTarget) < cdw s 36 := by
      rwa [Nat.mod_eq_of_lt (by omega)] at later
    have dist : cdw s 36 - eraWord (sto b s.currentTarget) ≤ 2^32 := by
      rw [mask64] at ok
      have e1 : (2^256 + cdw s 36 - eraWord (sto b s.currentTarget)) % 2^256 =
          cdw s 36 - eraWord (sto b s.currentTarget) := by omega
      simp only [Nat.reducePow] at e1 ok
      rw [e1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ok
      omega
    have xh := at1.hi
    have yh := at1.qhi
    ow at p
    have il := rowView_id_lt s b (cdw s 4)
    have ml := material_lt s b (cdw s 4)
    rcases ric_branch p with ⟨mz,_,p⟩ | ⟨mz,_,p⟩
    · -- material nonzero: `_oneTime(next.profile)`
      onorm at mz
      have mat : cdw s 132 ≠ 0 := by simpa using mz
      ow at p
      obtain ⟨_,_,e,p⟩ := Edit.call (k := 120) (by decide) rfl p
      onorm at e
      obtain ⟨a2,m2,_,f2,sa2,log2,rfl,r2,l2,u2,k2⟩ := oneTimeRun (n := n) fork (cdw_lt s 100) ⟨wf,fp,flo,hi⟩ e
      clear e
      rw [sto_state sa1] at *
      have k2' : Keeps M m2 f1 := fun i a h => k2 i a (by omega)
      have at2 := at1.keep lo k2'
      have pt2 := at2.ptr
      have hid2 := at2.id
      have hmat2 := at2.material
      unfold mword at pt2 hid2 hmat2
      rw [Nat.add_comm y 32] at hmat2
      have otl := oneTimeRaw_lt (sto b s.currentTarget) (cdw s 100)
      have wf2 := r2.wf
      have fp2 := r2.free
      have reus := (oneTimeRaw_zero (sto b s.currentTarget) (cdw s 100))
      ow at p
      obrto p with ot
      · ow at p
        mnorm [pt2, hid2] at p
        obrto p with same
        · ow at p
          mnorm [pt2, hmat2] at p
          ow at p
          obr p with diff
          onorm at ot same diff
          refine ⟨⟨⟨adv,n64,dist⟩,mat,reus.1 ot,.inr (Ne.symm diff)⟩,a2,_,_,f2,sa2.trans sa1,log2.trans log1,
            at2.keep lo (fun i a h => by unfold mword; mem_simp),
            ⟨by mem_disch,by mem_simp; exact fp2,r2.low,r2.high⟩,l2,u2,p⟩
        · ow at p
          obr p with diff
          onorm at ot same diff
          refine ⟨⟨⟨adv,n64,dist⟩,mat,reus.1 ot,.inl (Ne.symm same)⟩,a2,_,_,f2,sa2.trans sa1,log2.trans log1,
            at2.keep lo (fun i a h => by unfold mword; mem_simp),
            ⟨by mem_disch,by mem_simp; exact fp2,r2.low,r2.high⟩,l2,u2,p⟩
      · exfalso
        ow at p
        obr p with bad
        onorm at ot bad
        exact ot bad
    · exfalso
      onorm at mz
      ow at p
      obrto p with h1
      · onorm at h1
        simp_all
      · ow at p
        obr p with bad
        onorm at bad
        simp_all
  · ow at p
    obr p with bad
    onorm at later bad
    exact absurd bad later

end Blanc.Lift.FlatSafeOwner.Reset
