import FlatV.RowLoad
import FlatV.GenesisMaterial
import FlatV.GenesisRun
import FlatV.HeadRead

/-! `rowAt(row)`: the stored row, or row 0's computed genesis row, blanked when
its era or epoch is stale. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Row 0's genesis row: the root key of plan (1, 0, LSF, material). -/
def genesisData (s : Sevm) (b : Devm) : RowData :=
  let pk := genesisMaterial s b
  ⟨Flat.Storage.lsfId, pk, 0, 0, 0, 3, genesisStampOf s pk, 1, 0⟩

/-- The row `rowAt` loads before its freshness test. -/
def rawRow (s : Sevm) (b : Devm) (z : Nat) : RowData :=
  let w := sto b s.currentTarget
  if genesisFlag w z (eraWord w) then (if createdWord w = 0 then blank else genesisData s b)
  else loadData w (mapSlot (z % 2^128) 3)

/-- The epoch of group `z >> 64`'s stored head in the current era. -/
def storedEpoch (w : Nat → Nat) (z : Nat) : Nat :=
  w (headSlot (eraWord w) (z / 2^64 % 2^64) + 1) % 2^64

/-- `rowAt(row)`. -/
def rowView (s : Sevm) (b : Devm) (z : Nat) : RowData :=
  let w := sto b s.currentTarget
  let r := rawRow s b z
  if r.era % 2^64 = eraWord w ∧ r.epoch % 2^64 = storedEpoch w z then r else blank

/-- Closes a path that deletes the row: a blank row allocated at `fr`. -/
macro "rowdelete " c:term " at " fr:term : tactic =>
  `(tactic| (rw [ite_eq_right $c]
             refine ⟨_,_,_,$fr,$fr+128,$fr+320,?_,rfl,
               ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
               ⟨by mem_disch,?_,by omega,by omega⟩,by omega,by omega,?_⟩
             · simp only [loadState]
             all_goals (try intro i lo hi)
             all_goals (try unfold mword)
             all_goals mem_simp
             all_goals (try simp only [blank])))

/-- The freshness test at the end of `rowAt`: keep a row whose era is the current
one and whose epoch is its group's stored epoch, otherwise allocate a blank row. -/
theorem freshCut {z e x y fb fr n : Nat} {r : RowData} {a : Devm} {m : Mem} {g : Nat}
    (fork : CoveredFork s.benvStat.fork) (he : e < 2^64) (hz : z < 2^256) (hb : 128 ≤ fb)
    (at0 : RowAt m fb fr x y r) (room : Room m fr (320+n))
    (p0 : SFunc.RunCut prog s [] (St a (Nat.toB256 e :: Nat.toB256 x :: Nat.toB256 z :: tag :: S) m g)
      t_0c3f_c12 (Seg.done (.returned d))) :
    ∃ a' m' g' p' q' fe, a'.state = a.state ∧ d = St a' (Nat.toB256 p' :: S) m' g' ∧
      RowAt m' fb fe p' q' (if r.era % 2^64 = e ∧
          r.epoch % 2^64 = sto a s.currentTarget (headSlot e (z / 2^64 % 2^64) + 1) % 2^64 then r else blank) ∧
      Room m' fe n ∧ fr ≤ fe ∧ fe ≤ fr + 320 ∧ Keeps m m' fr := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have ra := at0.era
  have rp := at0.epoch
  have l1 := at0.lo
  have l2 := at0.hi
  unfold mword at ra rp
  have he' : e % 2^64 = e := Nat.mod_eq_of_lt he
  have hz' : z % 2^256 = z := Nat.mod_eq_of_lt hz
  have l3 := at0.qhi
  simp only [Nat.reducePow] at he' hz'
  have p := p0
  ow at p
  mnorm [Nat.add_comm 64 x, ra, he', mask64] at p
  obrto p with h1
  · ow at p
    okec at p
    ow at p
    okec at p
    ow at p
    mnorm [Nat.add_comm 96 x, rp, he', hz', mask64, scratch, Nat.add_comm 1 (mapSlot _ _)] at p
    simp only [flag_eq_zero, not_not] at h1
    obrto p with h2
    · ow at p
      mnorm [fp] at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      simp only [flag_eq_zero] at h2
      rowdelete (by unfold headSlot; simp only [Nat.reducePow]; omega) at fr
    · simp only [ne_eq, flag_eq_zero, not_not] at h2
      ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      rw [ite_eq_left (by unfold headSlot; simp only [Nat.reducePow]; omega)]
      refine ⟨_,_,gas,x,y,fr,by simp only [loadState],rfl,at0.keep hb ?_,
        ⟨by mem_disch,?_,by omega,by omega⟩,le_refl _,by omega,?_⟩
      all_goals (try intro i lo hi)
      all_goals (try unfold mword)
      all_goals mem_simp
      exact fp
  · ow at p
    obrto p with h2
    · ow at p
      mnorm [fp] at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      simp only [ne_eq, flag_eq_zero, not_not] at h1
      rowdelete (by omega) at fr
    · exact absurd (eqCheck_ne_zero h2) h1

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic _root_.Lean.Meta in
/-- Walk straight-line nodes until the cut run reaches the named tree. -/
elab "owuntil " c:ident " at " h:ident : tactic => do
  let target ← realizeGlobalConstNoOverloadWithInfo c
  let mut i := 0
  while i < 100000 do
    let reached ← withMainContext do
      let ld ← getLocalDeclFromUserName h.getId
      let ty := (← instantiateMVars ld.type).cleanupAnnotations
      let (k, args) := ty.getAppFnArgs
      if k == ``Blanc.Lift.SFunc.RunCut && args.size == 6 then
        let t ← whnfCore args[4]!
        return t.isConstOf target
      else return true
    if reached then break
    unless ← OwnerEvm.Walk.stepTac h do break
    i := i + 1

theorem rowLookup {z f n : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (8192+n))
    (hz : z < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0aa9_c100 (.returned d)) :
    ∃ a m g x y fe, a.state = b.state ∧ d = St a (Nat.toB256 x :: S) m g ∧
      RowAt m f fe x y (rowView s b z) ∧ Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 8192 ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have ep := eraWord_pos (sto b s.currentTarget)
  have p := run.cut
  ow at p
  mnorm [fp, List.set] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 112) (by decide) rfl p
  obtain ⟨a1,_,sa1,rfl⟩ := eraRun fork e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 174) (by decide) rfl p
  obtain ⟨a2,_,sa2,rfl⟩ := genesisRowRun fork e
  clear e
  rw [sto_state sa1] at p
  ow at p
  rcases ric_branch p with ⟨h,_,p⟩ | ⟨h,_,p⟩
  · simp only [flag_eq_zero] at h
    ow at p
    obtain ⟨_,_,e,p⟩ := enter (k := 177) (by decide) rfl p
    obtain ⟨a3,_,m3,sa3,rfl,at3,r3,k3⟩ := loadRun (f := f+320) (n := 7360+n) fork
      ⟨by mem_disch, by mem_simp, by omega, by omega⟩ e
    clear e
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    simp only [List.set] at p
    obtain ⟨a4,m4,g4,x4,y4,fe,sa4,rfl,at4,r4,l4,u4,k4⟩ :=
      freshCut (n := 7040+n) fork ep.2 (by omega) (by omega) at3
        ⟨r3.wf, r3.free, r3.low, by have := r3.high; omega⟩ p
    have st : sto a3 = sto b := sto_state (sa3.trans (sa2.trans sa1))
    rw [st] at at4
    refine ⟨a4,m4,g4,x4,y4,fe,sa4.trans (sa3.trans (sa2.trans sa1)),rfl,?_,
      ⟨r4.wf,r4.free,r4.low,by have := r4.high; omega⟩,by omega,by omega,?_⟩
    · rw [sto_state (sa2.trans sa1)] at at4
      have v : rowView s b z = if (loadData (sto b s.currentTarget) (mapSlot (z % 2^128) 3)).era % 2^64 =
            eraWord (sto b s.currentTarget) ∧
          (loadData (sto b s.currentTarget) (mapSlot (z % 2^128) 3)).epoch % 2^64 =
            sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) % 2^64
          then loadData (sto b s.currentTarget) (mapSlot (z % 2^128) 3) else blank := by
        unfold rowView rawRow storedEpoch
        simp only [h, ite_false]
      rw [v]
      exact at4.widen (by omega) (le_refl _)
    · refine Keeps.thenKeep ?_ (k3.thenKeep k4 (by omega)) (by omega)
      intro i lo hi
      unfold mword
      mem_simp
  · simp only [ne_eq, flag_eq_zero, not_not] at h
    ow at p
    mnorm [mask64] at p
    obrto p with hcr
    · have hc : createdWord (sto b s.currentTarget) ≠ 0 := by
        rw [sto_state (sa2.trans sa1)] at hcr
        simp only [flag_eq_zero] at hcr
        unfold createdWord
        omega
      ow at p
      obtain ⟨_,_,e,p⟩ := enter (k := 142) (by decide) rfl p
      obtain ⟨a3,m3,_,sa3,sc3,rfl⟩ := genesisMaterialRun fork (by mem_disch) e
      clear e
      ow at p
      obtain ⟨_,_,e,p⟩ := enter (k := 143) (by decide) rfl p
      obtain ⟨m4,_,r4,k4,h0,h1,h2,rfl⟩ :=
        genesisRun (f := f+320) (n := 3776+n) (genesisMaterial_lt _ _)
          (sc3.room ⟨by mem_disch, by mem_simp, by omega, by omega⟩) e
      clear e
      have fp4 := r4.free
      have wf4 := r4.wf
      simp only [genesisMaterial_load] at p h0
      ow at p
      mnorm [fp4, List.set] at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      owuntil t_0c3f_c12 at p
      mnorm [List.set] at p
      have gm : genesisMaterial s a2 = genesisMaterial s b := genesisMaterial_state (sa2.trans sa1)
      rw [gm] at p
      obtain ⟨a6,m6,g6,x6,y6,fe,sa6,rfl,at6,r6,l6,u6,k6⟩ :=
        freshCut (n := 4768+n) (fb := f) (fr := f+3104) (x := f+2464) (y := f+2912) (r := genesisData s b)
          fork ep.2 (by omega) lo (by
            refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
            all_goals unfold mword
            all_goals mem_simp
            all_goals simp only [genesisData, Flat.Storage.lsfId]) ⟨by mem_disch, by mem_simp, by omega, by omega⟩ p
      have st : sto a3 = sto b := sto_state (sa3.trans ((loadState _ _ _).trans (sa2.trans sa1)))
      rw [st] at at6
      have v : rowView s b z = if (genesisData s b).era % 2^64 = eraWord (sto b s.currentTarget) ∧
            (genesisData s b).epoch % 2^64 =
              sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1) % 2^64
            then genesisData s b else blank := by
        unfold rowView rawRow storedEpoch
        simp only [h, hc, ite_true, ite_false]
      refine ⟨a6,m6,g6,x6,y6,fe,sa6.trans (sa3.trans ((loadState _ _ _).trans (sa2.trans sa1))),rfl,?_,
        ⟨r6.wf,r6.free,r6.low,by have := r6.high; omega⟩,by omega,by omega,?_⟩
      · rw [v]
        exact at6
      · refine Keeps.thenKeep ?_ k6 (by omega)
        refine Keeps.thenKeep (b := m4) (g := f+2464) ?_ ?_ (by omega)
        · refine Keeps.thenKeep (g := f+320) ?_ k4 (by omega)
          refine Keeps.thenKeep ?_ sc3.keeps (le_refl f)
          intro i lo hi
          unfold mword
          mem_simp
        · intro i lo hi
          unfold mword
          mem_simp
    · simp only [ne_eq, flag_eq_zero, not_not] at hcr
      have hc : createdWord (sto b s.currentTarget) = 0 := by
        rw [sto_state (sa2.trans sa1)] at hcr
        unfold createdWord
        omega
      simp only [List.set] at p
      obtain ⟨a6,m6,g6,x6,y6,fe,sa6,rfl,at6,r6,l6,u6,k6⟩ :=
        freshCut (n := 7552+n) (fb := f) (fr := f+320) (x := f) (y := f+128) (r := blank)
          fork ep.2 (by omega) lo (by
            refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
            all_goals unfold mword
            all_goals mem_simp
            all_goals simp only [blank]) ⟨by mem_disch, by mem_simp, by omega, by omega⟩ p
      simp only [ite_self] at at6
      have v : rowView s b z = blank := by
        unfold rowView rawRow
        simp only [h, hc, ite_true, ite_self]
      refine ⟨a6,m6,g6,x6,y6,fe,sa6.trans ((loadState _ _ _).trans (sa2.trans sa1)),rfl,?_,
        ⟨r6.wf,r6.free,r6.low,by have := r6.high; omega⟩,by omega,by omega,?_⟩
      · rw [v]
        exact at6
      · refine Keeps.thenKeep ?_ k6 (by omega)
        intro i lo hi
        unfold mword
        mem_simp

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.rowLookup
