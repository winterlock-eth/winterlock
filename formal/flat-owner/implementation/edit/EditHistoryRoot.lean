import FlatV.EditCalls
import FlatV.EditDate
import FlatV.RowEra
import FlatV.GenesisRun
import FlatV.GenesisMaterial
import FlatV.HeadRead
import FlatV.Registration
import FlatV.EditLogFrame

/-! Copied from proof/reset (ResetHistory, 07370e80) into the edit namespace: `edit` calls
`historyRoot(signer)` at the install join and proof/reset is not on proof/port yet.
`historyRoot(row)` (entry 95): the row's dated history root, or for row 0 in era 1 before
the root row is written the computed genesis row's root `Registration.date(0, stamp,
_created)` (0 before `_created` is set). -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}

/-- `historyRoot(row)` on the state `b`. -/
def historyOf (s : Sevm) (b : Devm) (row : Nat) : Nat :=
  let w := sto b s.currentTarget
  if genesisFlag w row (eraWord w) then
    (if createdWord w = 0 then 0
     else dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord w))
  else w (mapSlot (row % 2^128) 6)

theorem historyOf_state {a : Devm} {row : Nat} (h : a.state = b.state) :
    historyOf s a row = historyOf s b row := by
  unfold historyOf
  rw [sto_state h, genesisMaterial_state h]

/-- `Registration.date(prior, stamp, at)` (entry 175) for any `at` word. -/
theorem historyDate {prior stamp at_ : Nat}
    (room : Room M f (160+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 at_ :: Nat.toB256 stamp :: Nat.toB256 prior :: tag :: S) M G)
      t_22a4_c175 (.returned d)) :
    dateHash prior stamp at_ ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 (dateHash prior stamp at_) :: S) m gas ∧
      Room m (f+160) n ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  mem_simp at p
  simp only [fp] at p
  onorm at p
  have length : Nat.toB256 (2^256 + (2^256 + (160+f) - f) % 2^256 - 32) = Nat.toB256 128 := by
    rw [show 2^256 + (2^256 + (160+f) - f) % 2^256 - 32 = 2^256 + 128 by omega, ← toB256_mod]
    simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,toB256_mod]
  simp only [Nat.reducePow] at length
  simp (disch := mem_disch) only [length, Nat.add_comm 32 f, read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reducePow, Nat.reduceMod,read128,Nat.add_assoc,Nat.reduceAdd,
    ← toU8_append,kec_toU8,← List.append_assoc] at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at h
  simp only [List.set] at eq
  cases eq
  refine ⟨?_,_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · unfold dateHash
    omega
  · mem_simp
    rw [Nat.add_comm 160 f]
  intro i l u
  unfold mword
  mem_simp

theorem historyRun {row : Nat} (fork : CoveredFork s.benvStat.fork) (hr : row < 2^256)
    (room : Room M f (4096+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 row :: tag :: S) M G) t_0ef4_c95 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧ a.logs = b.logs ∧ d = St a (Nat.toB256 (historyOf s b row) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 4096 ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 112) (by decide) rfl p
  obtain ⟨a1,_,sa1,rfl⟩ := eraRun fork e
  have log1 := silentCall (k := 112) (by decide) rfl e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 174) (by decide) rfl p
  have log2 := silentCall (k := 174) (by decide) rfl e
  obtain ⟨a2,_,sa2,rfl⟩ := genesisRowRun fork e
  clear e
  have sb : sto a2 s.currentTarget = sto b s.currentTarget := by rw [sto_state (sa2.trans sa1)]
  rw [sto_state sa1] at p
  ow at p
  rcases ric_branch p with ⟨flag,_,p⟩ | ⟨flag,_,p⟩
  · -- stored history root
    ow at p
    okec at p
    ow at p
    onorm at p
    simp only [scratch] at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    have nf : ¬ genesisFlag (sto b s.currentTarget) row (eraWord (sto b s.currentTarget)) := by
      intro h
      rw [ite_eq_left h] at flag
      exact absurd flag (by decide)
    refine ⟨_,_,gas,f,(loadState _ _ _).trans (sa2.trans sa1),(afterSload_logs ..).trans (log2.trans log1),
      St.congrStack ?_,⟨by mem_disch,by mem_simp; exact fp,lo,by omega⟩,le_rfl,by omega,
      fun i a h => by unfold mword; mem_simp⟩
    simp only [List.set, historyOf, ite_eq_right nf, sb, mask128]
  · onorm at flag
    ow at p
    onorm at p
    rcases ric_branch p with ⟨zero,_,p⟩ | ⟨nonzero,_,p⟩
    · ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      onorm at zero
      rw [sb, mask64] at zero
      have cz : createdWord (sto b s.currentTarget) = 0 := by
        unfold createdWord
        have := sto_lt b s.currentTarget 0
        simp only [Nat.reducePow] at zero this ⊢
        omega
      refine ⟨_,_,gas,f,(loadState _ _ _).trans (sa2.trans sa1),(afterSload_logs ..).trans (log2.trans log1),
        St.congrStack ?_,⟨wf,fp,lo,by omega⟩,le_rfl,by omega,fun _ _ _ => rfl⟩
      simp only [List.set, historyOf, ite_eq_left flag, ite_eq_left cz]
      rfl
    · onorm at nonzero
      rw [sb, mask64] at nonzero
      have cz : createdWord (sto b s.currentTarget) ≠ 0 := by
        unfold createdWord
        have := sto_lt b s.currentTarget 0
        simp only [Nat.reducePow] at nonzero this ⊢
        omega
      ow at p
      obtain ⟨_,_,e,p⟩ := call (k := 142) (by decide) rfl p
      have log3 := silentCall (k := 142) (by decide) rfl e
      obtain ⟨a3,m3,_,sa3,sc3,rfl⟩ := genesisMaterialRun fork wf e
      clear e
      have r3 := sc3.room ⟨wf,fp,lo,hi⟩
      have gm : genesisMaterial s (afterSload s a2 (Nat.toB256 0)) = genesisMaterial s b :=
        genesisMaterial_state ((loadState _ _ _).trans (sa2.trans sa1))
      rw [gm] at p
      ow at p
      obtain ⟨_,_,e,p⟩ := call (k := 143) (by decide) rfl p
      have log4 := silentCall (k := 143) (by decide) rfl e
      obtain ⟨m4,g4,r4,k4,_,_,_,rfl⟩ := genesisRun (n := n) (genesisMaterial_lt s b) r3 e
      clear e
      ow at p
      simp only [List.set] at p
      onorm at p
      have s3 : sto a3 s.currentTarget = sto b s.currentTarget := by
        rw [sto_state (sa3.trans ((loadState _ _ _).trans (sa2.trans sa1)))]
      have ce : (18446744073709551615 &&& sto b s.currentTarget 0 / 18446744073709551616 %
          115792089237316195423570985008687907853269984665640564039457584007913129639936) =
          createdWord (sto b s.currentTarget) := by
        rw [mask64]
        unfold createdWord
        have := sto_lt b s.currentTarget 0
        simp only [Nat.reducePow] at this ⊢
        omega
      rw [s3, ce] at p
      obtain ⟨_,_,e,p⟩ := call (k := 175) (by decide) rfl p
      have log5 := silentCall (k := 175) (by decide) rfl e
      have r4' : Room m4 (f+2144) (160+(1792+n)) := ⟨r4.wf,r4.free,r4.low,by have := r4.high; omega⟩
      obtain ⟨nz,m5,g5,rfl,r5,k5⟩ := historyDate r4' e
      clear e
      ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      have r5' : Room m5 (f+2304) n :=
        ⟨r5.wf,by have := r5.free; rwa [show f+2144+160 = f+2304 by omega] at this,by have := r5.low; omega,
          by have := r5.high; omega⟩
      refine ⟨_,_,gas,f+2304,(loadState _ _ _).trans (sa3.trans ((loadState _ _ _).trans (sa2.trans sa1))),
        (afterSload_logs ..).trans (log3.trans ((afterSload_logs ..).trans (log2.trans log1))),
        St.congrStack ?_,r5',by omega,by omega,
        (sc3.keeps.thenKeep k4 le_rfl).thenKeep (fun i a h => k5 i a (by omega)) le_rfl⟩
      simp only [List.set, historyOf, ite_eq_left flag, ite_eq_right cz]

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.historyRun
