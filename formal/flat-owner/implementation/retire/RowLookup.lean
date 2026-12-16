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

end Blanc.Lift.FlatSafeOwner
