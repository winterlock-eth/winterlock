import FlatV.SignVoteMemory
import FlatV.DigestMemory

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b d : Devm} {M : Mem} {f x y fe asked G : Nat} {n tag : B256}
  {S : List B256} {r : RowData}

theorem VoteAt.move {m : Mem} (v : VoteAt s M f asked n) (keep : Keeps M m (f+192)) :
    VoteAt s m f asked n := by
  obtain ⟨lo,a,b,c,d,e,g⟩ := v
  refine ⟨lo,?_,?_,?_,?_,?_,?_⟩ <;> rw [keep _ (by omega) (by omega)]
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact g

/-- The row `rowAt` returned to the vote: header at `x`, key at `y`, both between the vote's six words
and the free pointer `fe`, with 91616 bytes of room left. -/
structure Held (m : Mem) (f x y fe : Nat) (r : RowData) : Prop where
  key : RowAt m (f+192) fe x y r
  room : Room m fe 91616

theorem Held.scratch {m m' : Mem} (h : Held m f x y fe r) (wf : Mem.Wf m')
    (same : ∀ j, 64 ≤ j → mword m' j = mword m j) : Held m' f x y fe r :=
  ⟨h.key.keep (by omega) (fun j lo _ => same j (by omega)),
    ⟨wf,(same 64 (by decide)).trans h.room.free,h.room.low,h.room.high⟩⟩

/-- The field widths `rowAt` can return: the packed word's scope, start, height and rights, or the
genesis row's constants, or the blank row. -/
theorem rowView_widths (s : Sevm) (b : Devm) (z : Nat) :
    (rowView s b z).rights < 256 ∧ (rowView s b z).scope < 2^160 ∧ (rowView s b z).height < 256 ∧
      (rowView s b z).start < 2^64 := by
  unfold rowView rawRow
  dsimp only
  split <;> (try split) <;> (try split) <;>
    simp only [blank, genesisData, loadData, Nat.reducePow] <;> omega

private structure Holds (s : Sevm) (M : Mem) (f x y fe asked : Nat) (n : B256) (r : RowData) : Prop where
  key : Held M f x y fe r
  vote : VoteAt s M f asked n

private theorem Holds.read {m : Mem} (h : Holds s M f x y fe asked n r) (wf : Mem.Wf m)
    (same : ∀ j, 64 ≤ j → mword m j = mword M j) :
    Holds s m f x y fe asked n r :=
  ⟨h.key.scratch wf same,h.vote.move (fun j lo _ => same j (by omega))⟩

private def Continue (s : Sevm) (b d : Devm) (f x y fe asked : Nat) (n : B256) (r : RowData)
    (S : List B256) : Prop :=
  ∃ m gas, Holds s m f x y fe asked n r ∧
    SFunc.RunCut prog s [] (St b (Nat.toB256 y :: Nat.toB256 x ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: S) m gas) t_2cf9_c57 (.done (.returned d))

private theorem passed {x : B256}
    (p : SFunc.RunCut prog s [] (St b (x :: S) M G) t_2cc2_c57 (.done (.returned d))) :
    x = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b S M g) t_2cf9_c57 (.done (.returned d)) := by
  ow at p
  obr p with ok
  exact ⟨eqCheck_ne_zero ok,_,p⟩

private theorem passedMask {x : B256}
    (p : SFunc.RunCut prog s [] (St b (x :: S) M G) t_2cb0_c56 (.done (.returned d))) : x = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact (passed p).1

private theorem passedAccount {x : B256}
    (p : SFunc.RunCut prog s [] (St b (x :: S) M G) t_2c8b_c54 (.done (.returned d))) : x = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact passedMask p

private theorem maskCheck (bound : r.rights < 256) (h : Holds s M f x y fe asked n r)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (if kind s = 2 then 16 else 8) ::
      Nat.toB256 y :: Nat.toB256 x :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) :: Nat.toB256 f :: S) M G)
      t_2ca4_c55 (.done (.returned d))) :
    r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧ Continue s b d f x y fe asked n r S := by
  have high := h.key.room.high
  have qhi := h.key.key.qhi
  have qlo := h.key.key.qlo
  have phi := h.key.key.hi
  have plo := h.key.key.lo
  have wf := h.key.room.wf
  have rts := h.key.key.rights
  unfold mword at rts
  ow at p
  obrto p with mask
  swap
  · exact (mask (passed p).1).elim
  ow at p
  obr p with ok
  refine ⟨?_,_,_,h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp),p⟩
  onorm at mask
  rw [Nat.add_comm 160 y,rts] at mask
  onorm at mask
  intro absent
  have small : (if kind s = 2 then 16 else 8) < 2^256 := by split <;> decide
  simp only [Nat.reducePow] at small
  rw [Nat.mod_eq_of_lt small,absent] at mask
  exact mask rfl

private theorem useMask {bad : B256} (bound : r.rights < 256) (h : Holds s M f x y fe asked n r)
    (p : SFunc.RunCut prog s [] (St b (bad ::
      Nat.toB256 y :: Nat.toB256 x :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) :: Nat.toB256 f :: S) M G)
      t_2c8b_c54 (.done (.returned d))) :
    bad = 0 ∧ r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧ Continue s b d f x y fe asked n r S := by
  have high := h.key.room.high
  have qhi := h.key.key.qhi
  have qlo := h.key.key.qlo
  have phi := h.key.key.hi
  have plo := h.key.key.lo
  have wf := h.key.room.wf
  have msg := h.vote.message
  unfold mword at msg
  ow at p
  obrto p with good
  swap
  · exact (good (passedMask p)).elim
  refine ⟨good,?_⟩
  ow at p
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨nonzero,_,p⟩
  · onorm at zero
    rw [Nat.add_comm 96 f,msg] at zero
    have ne : kind s ≠ 2 := by
      intro eq
      rw [flag,ite_eq_left eq] at zero
      contradiction
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    onorm at p
    have selected : (8 : Nat) = (if kind s = 2 then 16 else 8) := (ite_eq_right ne).symm
    rw [selected] at p
    exact maskCheck bound (h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp)) p
  onorm at nonzero
  rw [Nat.add_comm 96 f,msg] at nonzero
  have eq : kind s = 2 := by
    by_contra ne
    rw [flag,ite_eq_right ne] at nonzero
    exact nonzero rfl
  swalk 2 at p
  onorm at p
  have selected : (16 : Nat) = (if kind s = 2 then 16 else 8) := (ite_eq_left eq).symm
  rw [selected] at p
  exact maskCheck bound (h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp)) p

private theorem scopeCheck {z : B256} (bound : r.rights < 256) (small : r.scope < 2^160)
    (h : Holds s M f x y fe asked n r)
    (p : SFunc.RunCut prog s [] (St b (z :: Nat.toB256 y :: Nat.toB256 x ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: S) M G) t_2c2e_c137 (.done (.returned d))) :
    (r.scope = 0 ∨ r.scope = account s) ∧ r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧
      Continue s b d f x y fe asked n r S := by
  have high := h.key.room.high
  have qhi := h.key.key.qhi
  have qlo := h.key.key.qlo
  have phi := h.key.key.hi
  have plo := h.key.key.lo
  have wf := h.key.room.wf
  have acct := h.vote.account
  have sc := h.key.key.scope
  have addr := account_lt s
  unfold mword at sc acct
  ow at p
  obrto p with absent
  · swalk 15 at p
    obtain ⟨eq,rest⟩ := useMask bound (h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp)) p
    refine ⟨.inr ?_,rest⟩
    onorm at eq
    simp only [read_snd,read_extend,Nat.add_comm 32 f,Nat.add_comm 64 y,sc,acct] at eq
    onorm at eq
    rw [Nat.and_comm, and_160, Nat.mod_eq_of_lt small,Nat.and_comm, and_160,Nat.mod_eq_of_lt addr] at eq
    omega
  obtain ⟨_,rest⟩ := useMask bound (h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp)) p
  refine ⟨.inl ?_,rest⟩
  onorm at absent
  rw [sc] at absent
  onorm at absent
  rw [Nat.and_comm,and_160] at absent
  omega

private theorem accountCheck (bound : r.rights < 256) (small : r.scope < 2^160)
    (h : Holds s M f x y fe asked n r)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 x :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: S) M G) t_2c06_c137 (.done (.returned d))) :
    account s ≠ 0 ∧ (r.scope = 0 ∨ r.scope = account s) ∧
      r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧ Continue s b d f x y fe asked n r S := by
  have high := h.key.room.high
  have qhi := h.key.key.qhi
  have qlo := h.key.key.qlo
  have phi := h.key.key.hi
  have plo := h.key.key.lo
  have wf := h.key.room.wf
  have acct := h.vote.account
  have ptr := h.key.key.ptr
  have addr := account_lt s
  unfold mword at ptr acct
  ow at p
  obrto p with nonzero
  swap
  · exact (nonzero (passedAccount p)).elim
  onorm at p nonzero
  simp only [read_snd,read_extend,acct,ptr,List.set] at p nonzero
  refine ⟨?_,scopeCheck bound small (h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp)) p⟩
  onorm at nonzero
  rw [Nat.and_comm,and_160] at nonzero
  omega

/-- The permission tests read the selected live row. Message signatures
require bit 4, while either Safe transaction lane requires bit 3. -/
theorem rights (fork : CoveredFork s.benvStat.fork) (room : Room M (f+192) (100000-192))
    (vote : VoteAt s M f asked n) (hr : row s < 2^128) (_hk : kind s ≤ 2)
    (run : SFunc.Run prog s (St b (Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_2bf7_c137 (.returned d)) :
    let r := rowView s b (row s)
    account s ≠ 0 ∧ (r.scope = 0 ∨ r.scope = account s) ∧
      r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧
      ∃ (c : Devm) (x y fe : Nat) (m : Mem) (gas : Nat), c.state = b.state ∧
        Held m f x y fe r ∧ VoteAt s m f asked n ∧
        SFunc.RunCut prog s [] (St c (Nat.toB256 y :: Nat.toB256 x ::
          Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
          Nat.toB256 f :: tag :: S) m gas) t_2cf9_c57 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have ptr := vote.row
  unfold mword at ptr
  have p := run.cut
  ow at p
  obtain ⟨_,c,a,p⟩ := call (k := 100) (by decide) rfl p
  onorm at a
  rw [ptr] at a
  obtain ⟨c',m,g,x,y,fe,same,rfl,key,left,low,up,keeps⟩ := rowLookup (M := (M.read f 32).2) (f := f+192)
    (n := 91616) fork ⟨by mem_disch,fp,lo,by omega⟩ hr a
  let r := rowView s b (row s)
  have size := rowView_widths s b (row s)
  have h : Holds s m f x y fe asked n r :=
    ⟨⟨key,left⟩,vote.move (fun j l u => (keeps j l u).trans (by unfold mword; mem_simp))⟩
  obtain ⟨nz,sc,mask,_,_,ready,p⟩ := accountCheck size.1 size.2.1 h p
  exact ⟨nz,sc,mask,c',x,y,fe,_,_,same,ready.key,ready.vote,p⟩

end Blanc.Lift.FlatSafeOwner.Sign
