import FlatV.EditEvents
import FlatV.EditCalls
import FlatV.EditPack
import FlatV.Registration

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}

/-- The fourth word is the executing block's NUMBER. Input height is
supplied by the caller's NUMBER instruction, never decoded from calldata. -/
theorem datedHash {prior stamp : Nat} (room : Room M f (160+n))
    (run : SFunc.Run prog s (St b (s.benvStat.number.toB256 ::
      Nat.toB256 stamp :: Nat.toB256 prior :: tag :: S) M G) t_2974_c154 (.returned d)) :
    let hash := dateHash prior stamp s.benvStat.number
    hash ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 hash :: S) m gas ∧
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
    toB256_toU8_be,toNat_toB256',Nat.reducePow, Nat.reduceMod,read128,Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at p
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

private theorem eventSame (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] b afterDate (.done (.returned d))) : d.getStor = b.getStor := by
  obtain ⟨t,h,path⟩ := Routes.trace fork (by decide +kernel : Routes.safe afterDate = true) p.uncut
  rw [show Routes.scan afterDate = [[]] by decide +kernel] at h
  simp only [List.mem_singleton] at h
  subst t
  exact path.readOnly (by decide)

/-- The extra write occurs only after the ordinary row has been assigned. -/
structure DateWrite (s : Sevm) (b d : Devm) (target stamp oldRoot : Nat) : Prop where
  root : sto d s.currentTarget (mapSlot target 7) = dateHash oldRoot stamp s.benvStat.number
  nonzero : dateHash oldRoot stamp s.benvStat.number ≠ 0
  other : ∀ j, j % 2^256 ≠ mapSlot target 7 % 2^256 → sto d s.currentTarget j = sto b s.currentTarget j

theorem datedLogs {x y a hp c t e h j : B256} {ptr stamp target oldRoot : Nat}
    {fields : Nat → Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (160+managerSpace)) (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (size : target < 2^128)
    (p : SFunc.RunCut prog s [] (St b (x :: y :: Nat.toB256 stamp :: a :: hp :: c :: t :: e ::
      Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: h :: j :: S) M G)
      events (.done (.returned d))) :
    DateWrite s b d target stamp oldRoot ∧ Space d.memory managerSpace ∧
      d.logs = b.logs ++ [installedLog s (Nat.toB256 stamp) e a t c,
        writtenLog s (Nat.toB256 target) (Nat.toB256 stamp) (toU8 (fieldBytes fields))] := by
  have hS := fork.shanghaiOnwards
  ow at p
  obtain ⟨_,_,a1,p⟩ := call (k := 154) (by decide) rfl p
  obtain ⟨nz,m,_,rfl,⟨wf,fp,l,u⟩,keep⟩ := datedHash room a1
  ow at p
  okec at p
  walk 4 at p
  onorm at p
  simp only [scratch] at p
  have same := eventSame fork p
  obtain ⟨space,payload,logs,encoded⟩ := eventLogs (f := f+160) (by
    refine ⟨by mem_disch,?_,l,u⟩
    mem_simp
    exact fp) p
  have data := encoded (fields := fields) rfl (by omega)
    ((key.transport keep lo outside).transport (f:=f) (by
      intro i l u
      unfold mword
      mem_simp) lo outside) fits
  simp only [data,afterSstore_logs] at logs
  refine ⟨⟨?_,nz,?_⟩,space,logs⟩
  · rw [sto_of_stor (congrFun same),sto_St,sto_afterSstore,and128,Nat.mod_eq_of_lt size,ite_eq_left rfl,
      Nat.mod_eq_of_lt (show dateHash oldRoot stamp s.benvStat.number < 2^256 from Hk_lt _)]
  · intro j sep
    rw [sto_of_stor (congrFun same),sto_St,sto_afterSstore,and128,Nat.mod_eq_of_lt size,ite_eq_right sep]

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.datedHash
#print axioms Blanc.Lift.FlatSafeOwner.Edit.datedLogs
