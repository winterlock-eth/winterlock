import FlatV.SignVoteMemory

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b d : Devm} {M : Mem} {f i asked G : Nat} {n tag : B256}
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

private structure Holds (s : Sevm) (M : Mem) (i f asked : Nat) (n : B256) (r : RowData) : Prop where
  low : f+192 ≤ i
  key : RowFrame M i 98000 r
  vote : VoteAt s M f asked n

private theorem Holds.read {m : Mem} (h : Holds s M i f asked n r) (wf : Mem.Wf m)
    (same : ∀ j, 64 ≤ j → mword m j = mword M j) :
    Holds s m i f asked n r :=
  ⟨h.low,h.key.scratch wf same,h.vote.move (fun j lo _ => same j (by omega))⟩

private def Continue (s : Sevm) (b d : Devm) (i f asked : Nat) (n : B256) (r : RowData)
    (S : List B256) : Prop :=
  ∃ m gas, Holds s m i f asked n r ∧
    SFunc.RunCut prog s [] (St b (Nat.toB256 (i+128) :: Nat.toB256 i ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: S) m gas) t_27cd_c48 (.done (.returned d))

private theorem passed {x : B256}
    (p : SFunc.RunCut prog s [] (St b (x :: S) M G) t_2796_c48 (.done (.returned d))) :
    x = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b S M g) t_27cd_c48 (.done (.returned d)) := by
  ow at p
  obr p with ok
  exact ⟨eqCheck_ne_zero ok,_,p⟩

private theorem passedMask {x : B256}
    (p : SFunc.RunCut prog s [] (St b (x :: S) M G) t_2784_c47 (.done (.returned d))) : x = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact (passed p).1

private theorem passedAccount {x : B256}
    (p : SFunc.RunCut prog s [] (St b (x :: S) M G) t_275f_c45 (.done (.returned d))) : x = 0 := by
  ow at p
  obrto p with h
  · exact h
  exact passedMask p

private theorem maskCheck (bound : r.rights < 256) (h : Holds s M i f asked n r)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (if kind s = 2 then 16 else 8) ::
      Nat.toB256 (i+128) :: Nat.toB256 i :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) :: Nat.toB256 f :: S) M G)
      t_2778_c46 (.done (.returned d))) :
    r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧ Continue s b d i f asked n r S := by
  have high := h.key.room.high
  have wf := h.key.room.wf
  have rts := h.key.rights
  unfold mword at rts
  ow at p
  obrto p with mask
  swap
  · exact (mask (passed p).1).elim
  ow at p
  obr p with ok
  refine ⟨?_,_,_,h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp),p⟩
  onorm at mask
  rw [show 160+(i+128) = i+288 by omega,rts] at mask
  onorm at mask
  intro absent
  have small : (if kind s = 2 then 16 else 8) < 2^256 := by split <;> decide
  simp only [Nat.reducePow] at small
  rw [Nat.mod_eq_of_lt small,absent] at mask
  exact mask rfl

private theorem useMask {bad : B256} (bound : r.rights < 256) (h : Holds s M i f asked n r)
    (p : SFunc.RunCut prog s [] (St b (bad ::
      Nat.toB256 (i+128) :: Nat.toB256 i :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) :: Nat.toB256 f :: S) M G)
      t_275f_c45 (.done (.returned d))) :
    bad = 0 ∧ r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧ Continue s b d i f asked n r S := by
  have high := h.key.room.high
  have low := h.low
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
  walk 2 at p
  onorm at p
  have selected : (16 : Nat) = (if kind s = 2 then 16 else 8) := (ite_eq_left eq).symm
  rw [selected] at p
  exact maskCheck bound (h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp)) p

private theorem scopeCheck {x : B256} (bound : r.rights < 256) (small : r.scope < 2^160)
    (h : Holds s M i f asked n r)
    (p : SFunc.RunCut prog s [] (St b (x :: Nat.toB256 (i+128) :: Nat.toB256 i ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: S) M G) t_2702_c105 (.done (.returned d))) :
    (r.scope = 0 ∨ r.scope = account s) ∧ r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧
      Continue s b d i f asked n r S := by
  have high := h.key.room.high
  have low := h.low
  have wf := h.key.room.wf
  have acct := h.vote.account
  have sc := h.key.scope
  have addr := account_lt s
  unfold mword at sc acct
  ow at p
  obrto p with absent
  · walk 15 at p
    obtain ⟨eq,rest⟩ := useMask bound (h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp)) p
    refine ⟨.inr ?_,rest⟩
    onorm at eq
    simp only [read_snd,read_extend,show i+128+64 = i+192 by omega,
      Nat.add_comm 32 f,show 64+(i+128) = i+192 by omega,sc,acct] at eq
    onorm at eq
    rw [Nat.and_comm, and_160, Nat.mod_eq_of_lt small,Nat.and_comm, and_160,Nat.mod_eq_of_lt addr] at eq
    omega
  obtain ⟨_,rest⟩ := useMask bound (h.read (by mem_disch) (by intro j lo; unfold mword; mem_simp)) p
  refine ⟨.inl ?_,rest⟩
  onorm at absent
  rw [show i+128+64 = i+192 by omega,sc] at absent
  onorm at absent
  rw [Nat.and_comm,and_160] at absent
  omega

private theorem accountCheck (bound : r.rights < 256) (small : r.scope < 2^160)
    (h : Holds s M i f asked n r)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: S) M G) t_26da_c105 (.done (.returned d))) :
    account s ≠ 0 ∧ (r.scope = 0 ∨ r.scope = account s) ∧
      r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧ Continue s b d i f asked n r S := by
  have high := h.key.room.high
  have low := h.low
  have wf := h.key.room.wf
  have acct := h.vote.account
  have ptr := h.key.ptr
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
      Nat.toB256 f :: tag :: S) M G) t_26cb_c105 (.returned d)) :
    let r := lookupData (sto b s.currentTarget) (row s)
    account s ≠ 0 ∧ (r.scope = 0 ∨ r.scope = account s) ∧
      r.rights &&& (if kind s = 2 then 16 else 8) ≠ 0 ∧
      ∃ (c : Devm) (i : Nat) (m : Mem) (gas : Nat), c.getStor = b.getStor ∧ f+192 ≤ i ∧
        RowFrame m i 98000 r ∧ VoteAt s m f asked n ∧
        SFunc.RunCut prog s [] (St c (Nat.toB256 (i+128) :: Nat.toB256 i ::
          Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
          Nat.toB256 f :: tag :: S) m gas) t_27cd_c48 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have ptr := vote.row
  unfold mword at ptr
  have p := run.cut
  ow at p
  obtain ⟨_,c,a,p⟩ := call (k := 75) (by decide) rfl p
  onorm at a
  rw [ptr] at a
  obtain ⟨same,i,stack,key,low,keeps⟩ := rowLookup (M := (M.read f 32).2) (f := f+192) (n := 98000) fork
    ⟨by mem_disch,fp,lo,by omega⟩ hr a
  rw [St.self stack rfl] at p
  let r := lookupData (sto b s.currentTarget) (row s)
  have size : r.rights < 256 ∧ r.scope < 2^160 := by
    simp only [r,lookupData]
    split_ifs
    · exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
    all_goals exact ⟨by decide,by decide⟩
  have h : Holds s c.memory i f asked n r := ⟨low,key,vote.move (fun j l u => keeps j l u)⟩
  obtain ⟨nz,sc,mask,_,_,ready,p⟩ := accountCheck size.1 size.2 h p
  exact ⟨nz,sc,mask,c,i,_,_,same,low,ready.key,ready.vote,p⟩

end Blanc.Lift.FlatSafeOwner.Sign
