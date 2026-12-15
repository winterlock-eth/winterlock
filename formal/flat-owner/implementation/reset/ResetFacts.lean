import FlatV.ResetGuard
import FlatV.ResetBeginHash
import FlatV.EditFact
import FlatV.RetireManager

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G i f : Nat} {tag : B256} {S : List B256}

def releaseFact (s : Sevm) (initial : Devm) := factHash 3 (issuerKey s initial).id
def acceptFact (s : Sevm) := factHash 4 (cdw s 100)

private theorem successor {last : B256}
    (run : SFunc.Run prog s (St b (Nat.toB256 68 :: last :: tag :: S) M G)
      t_2d1b_c74 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (cdw s 68) :: S) M gas := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 116) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := arg128 a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

private theorem post (fork : CoveredFork s.benvStat.fork)
    (space : Space b.memory managerSpace) (hr : cdw s 68 < 2^128)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: (args s ++ tag :: S)) b.memory G)
      t_0ce8_c94 (.done (.returned d))) :
    d.getStor = b.getStor ∧ d.logs = b.logs ∧ Manager s d (Nat.toB256 (cdw s 68)) := by
  unfold args at p
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 74) (by decide) rfl p
  obtain ⟨_,rfl⟩ := successor a
  ow at p
  obtain ⟨after,Y,_,same,len,⟨_,check⟩,p⟩ := Edit.skip (k := 90) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have logs := silentCall (k := 90) (by decide) rfl check
  exact ⟨same,logs,(manager_check (n := 0) hr space fork check).1.transport same⟩

def priorRoot (s : Sevm) (b : Devm) := words s b (mapSlot (cdw s 4) 7)

/-- Read the issuing row's root before changing the era or replacing any rows. -/
private theorem readRoot (fork : CoveredFork s.benvStat.fork) (signer : cdw s 4 < 2^128)
    (init : b.getStor = initial.getStor) (space : Room M (f+128) 109872)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 f :: Nat.toB256 3304 ::
      Nat.toB256 i :: (args s ++ tag :: S)) M G) t_0c9d_c94 (.done (.returned d))) :
    ∃ c m gas, c.getStor = initial.getStor ∧ c.logs = b.logs ∧
      Room m (f+128) 109872 ∧ Keeps M m (f+128) ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 (priorRoot s initial) :: Nat.toB256 32 ::
        Nat.toB256 f :: Nat.toB256 3304 :: Nat.toB256 i :: (args s ++ tag :: S)) m gas)
        (tailAt 18 t_0c9d_c94) (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := space
  simp only [args,List.cons_append,List.nil_append] at p
  ow at p
  okec at p
  walk 1 at p
  onorm at p
  simp only [List.set,and128,Nat.mod_eq_of_lt signer,scratch] at p
  rw [sto_of_stor (congrFun init) s.currentTarget] at p
  refine ⟨_,_,_,?_,?_,⟨by mem_disch,?_,lo,hi⟩,?_,p⟩
  · funext a
    simp only [afterSload_getStor,init]
  · simp only [afterSload_logs]
  · mem_simp
    exact fp
  intro j l h
  unfold mword
  mem_simp

/-- Both verifier calls have returned. Re-read the issuer and construct the
two nonzero role facts. After the write, the manager check uses the new row. -/
theorem facts (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (signer : cdw s 4 < 2^128) (space : Room b.memory f 110000) (issuer : IssuerAt s initial b.memory i f)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: (args s ++ tag :: S)) b.memory G)
      t_0c8b_c94 (.done (.returned d))) :
    releaseFact s initial ≠ 0 ∧ acceptFact s ≠ 0 ∧
    ∃ c m gas t tail after, c.getStor = initial.getStor ∧ c.logs = b.logs ∧
      Room m (f+384) (160+50000) ∧ PlanAt s m f ∧
      SFunc.Run prog s (St c (Nat.toB256 (acceptFact s) :: Nat.toB256 (releaseFact s initial) ::
        Nat.toB256 (lookup s initial 4).stamp :: Nat.toB256 (priorRoot s initial) :: Nat.toB256 f :: t :: tail) m gas)
          t_1911_c137 (.returned after) ∧
      (Space after.memory managerSpace → cdw s 68 < 2^128 →
        d.getStor = after.getStor ∧ d.logs = after.logs ∧ Manager s d (Nat.toB256 (cdw s 68))) := by
  simp only [args,List.cons_append,List.nil_append] at p
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 93) (by decide) rfl p
  obtain ⟨_,_,rfl,allocated,plan,copied,_,_⟩ := copy (u := 109872) space a
  obtain ⟨_,m,_,before,quiet,⟨wf,fp,lo,hi⟩,kept,p⟩ := readRoot fork signer init allocated p
  have copied' := copied.thenKeep kept (Nat.le_add_right f 128)
  ow at p
  obtain ⟨low,high,atI,prior,id⟩ := issuer.move copied' (Nat.le_add_right f 128)
  unfold mword at atI prior id
  onorm at p
  simp only [read_snd,read_extend,atI,prior] at p
  onorm at p
  simp only [id,List.set] at p
  obtain ⟨_,d1,a,p⟩ := call (k := 100) (by decide) rfl p
  have logs1 := silentCall (k := 100) (by decide) rfl a
  have same1 := unchanged (k := 100) fork (by decide) rfl a
  have go := grant (f := f+128) (n := 109744) (run := a)
  obtain ⟨room,keep,st,auth⟩ := go ⟨((wf.extend _ _).extend _ _).extend _ _,fp,lo,hi⟩
  have first : Keeps m d1.memory (f+128) := Keeps.thenKeep (a := m) (by intro j l h; rfl) keep le_rfl
  rw [St.self st rfl] at p
  ow at p
  onorm at p
  obtain ⟨_,d2,a,p⟩ := call (k := 100) (by decide) rfl p
  have logs2 := silentCall (k := 100) (by decide) rfl a
  have same2 := unchanged (k := 100) fork (by decide) rfl a
  obtain ⟨left,second,st,acc⟩ := grant (n := 109616) room a
  rw [St.self st rfl] at p
  ow at p
  obtain ⟨_,after,run,p⟩ := call (k := 137) (by decide) rfl p
  obtain ⟨Y,st,len⟩ := run.entry_stack_below _root_.id cert_check fork (k := 137) rfl rfl
    (List.take_append_drop 6 _).symm
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil))))))
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  rw [St.stack] at st
  rw [St.self st rfl] at p
  refine ⟨auth,acc,d2,_,_,_,_,after,same2.trans (same1.trans before),logs2.trans (logs1.trans quiet),?_,?_,run,?_⟩
  · exact ⟨left.wf,left.free,left.low,by have := left.high; omega⟩
  · exact plan.kept le_rfl (kept.thenKeep (first.thenKeep second (Nat.le_add_right _ _)) le_rfl)
  exact fun mem bound => post fork mem bound p

end Blanc.Lift.FlatSafeOwner.Reset
