import FlatV.EditRegister
import FlatV.EditAdvance
import FlatV.EditLogFrame

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem relayDomain {f n : Nat} {hp : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (160+n))
    (p : SFunc.RunCut prog s [] (St b (hp :: Nat.toB256 0 :: S) M G) t_2036_c101 (.done (.returned d))) :
    ∃ m gas, Room m (f+160) n ∧ Keeps M m f ∧ SFunc.RunCut prog s [] (St (afterSload s b (Nat.toB256 1))
      (Nat.toB256 (domainWord s (sto b s.currentTarget 1)) :: Nat.toB256 0 :: hp :: S)
      m gas) t_209f_c143 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  onorm at p
  have sz := domainLength f
  simp only [Nat.reducePow] at sz
  simp only [sz,List.set] at p
  simp only [Nat.add_comm 32 f,Nat.add_comm 160 f] at p
  simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,read128,Nat.add_assoc,Nat.reduceAdd,
    ← toU8_append, kec_toU8, ← List.append_assoc] at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,p⟩
  · mem_simp
  intro i a h
  unfold mword
  mem_simp

theorem relayPrefix {dest : Nat} {fields : Nat → Nat} {extra authority prior oldRoot ptr : Nat} (fork : CoveredFork s.benvStat.fork)
    {f : Nat} (room : Room M f (1504+managerSpace)) (ht : dest < 2^128)
    (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f) (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run prog s (St b (Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
        Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) M G) t_202b_c101 (.returned d)) :
    let w := sto b s.currentTarget
    ∃ c m g, let v := sto c s.currentTarget
      HeadUpdate dest fields w v ∧ c.logs = b.logs ∧ Room m (f+736) (768+managerSpace) ∧ Keeps M m f ∧
      HeadAt m (f+480) (installHash dest fields w) (epochAt dest w) (countAt dest w) ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 (domainWord s (v 1)) :: Nat.toB256 0 :: Nat.toB256 (f+480) ::
        Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
        Nat.toB256 ptr :: Nat.toB256 dest :: tag :: S) m g) t_209f_c143 (.done (.returned d)) := by
  have p := run.cut
  have hS := fork.shanghaiOnwards
  ow at p
  obtain ⟨_,c,h,p⟩ := call (k := 98) (by decide) rfl p
  obtain ⟨r,keep,stack,adv,head⟩ := advanceFields (n := 928+managerSpace) fork room ht lo outside key fits h
  rw [St.self stack rfl] at p
  obtain ⟨m,gas,rem,k,p⟩ := relayDomain (n := 768+managerSpace) fork r p
  rw [show f+576+160 = f+736 by omega] at rem
  have head' : HeadAt m (f+480) (installHash dest fields (sto b s.currentTarget))
      (epochAt dest (sto b s.currentTarget)) (countAt dest (sto b s.currentTarget)) :=
    ⟨(k _ (by omega) (by omega)).trans head.digestWord,
     (k _ (by omega) (by omega)).trans head.epochWord,
     (k _ (by omega) (by omega)).trans head.countWord⟩
  have same : sto (afterSload s c (Nat.toB256 1)) s.currentTarget = sto c s.currentTarget :=
    funext fun _ => sto_afterSload ..
  refine ⟨afterSload s c (Nat.toB256 1),m,gas,?_,?_,rem,keep.thenKeep k (by omega),head',?_⟩
  · rw [same]; exact adv
  · rw [afterSload_logs]; exact silentCall (k := 98) (by decide) rfl h
  · rw [same]; exact p

/-- Registration binds the post-update domain and new group head to both facts. -/
theorem relayFields {dest : Nat} {fields : Nat → Nat} {extra authority prior oldRoot ptr : Nat} (fork : CoveredFork s.benvStat.fork)
    {f : Nat} (room : Room M f (1504+managerSpace)) (ht : dest < 2^128)
    (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f) (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run prog s (St b (Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
        Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) M G) t_202b_c101 (.returned d)) :
    let w := sto b s.currentTarget
    ∃ c m g y a, let v := sto c s.currentTarget
      let stamp := bindHash prior (contextHash (domainWord s (v 1)) (dest)
        (installHash dest fields w) (epochAt dest w) (countAt dest w)) authority extra
      HeadUpdate dest fields w v ∧ Room m (f+1216) (288+managerSpace) ∧ Keeps M m f ∧
        mword m (f+480+32) = Nat.toB256 (epochAt dest w) ∧ stamp ≠ 0 ∧
        SFunc.RunCut prog s [] (St c (Nat.toB256 stamp :: y :: a :: Nat.toB256 (f+480) ::
          Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
          Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) m g) t_20f0_c143 (.done (.returned d)) := by
  obtain ⟨c,m,_,adv,_,rem,keep,head',p⟩ := relayPrefix fork room ht lo outside key fits run
  obtain ⟨nz,post,mem,gas,y,same,_,r',k',p⟩ := register rem ht (by omega) head'
    (by unfold epochAt; omega) (by rw [← adv.count]; omega) p
  rw [show f+736+480 = f+1216 by omega] at r'
  have eq : sto post s.currentTarget = sto c s.currentTarget := by
    funext j
    exact sto_of_stor (congrFun same) _ _
  refine ⟨post,mem,gas,y,
    Nat.toB256 (contextHash (domainWord s (sto c s.currentTarget 1)) dest
      (installHash dest fields (sto b s.currentTarget)) (epochAt dest (sto b s.currentTarget))
      (countAt dest (sto b s.currentTarget))),?_,r',keep.thenKeep k' (by omega),
    (k' _ (by omega) (by omega)).trans head'.epochWord,?_,?_⟩
  · rw [eq]; exact adv
  · rw [eq]; exact nz
  · rw [eq]; exact p

theorem relay {extra authority prior oldRoot ptr : Nat} (fork : CoveredFork s.benvStat.fork)
    {f : Nat} (room : Room M f (1504+managerSpace)) (ht : cdw s 36 < 2^128)
    (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f) (key : KeyAt s M ptr 68) (fits : Fits s 68)
    (run : SFunc.Run prog s (St b (Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
        Nat.toB256 ptr :: Nat.toB256 (cdw s 36) :: tag :: S) M G) t_202b_c101 (.returned d)) :
    let w := sto b s.currentTarget
    ∃ c m g y a, let v := sto c s.currentTarget
      let stamp := bindHash prior (contextHash (domainWord s (v 1)) (cdw s 36)
        (writeHash s w) (oldEpoch s w) (newCount s w)) authority extra
      Advanced s w v ∧ Room m (f+1216) (288+managerSpace) ∧ Keeps M m f ∧
        mword m (f+480+32) = Nat.toB256 (oldEpoch s w) ∧ stamp ≠ 0 ∧
        SFunc.RunCut prog s [] (St c (Nat.toB256 stamp :: y :: a :: Nat.toB256 (f+480) ::
          Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
          Nat.toB256 ptr :: Nat.toB256 (cdw s 36) :: tag :: S) m g) t_20f0_c143 (.done (.returned d)) := by
  obtain ⟨c,m,g,y,a,h,space,keep,epoch,nz,p⟩ := relayFields fork room ht lo outside key.generic fits.generic run
  exact ⟨c,m,g,y,a,h.edit,space,keep,epoch,nz,p⟩

/-- The non-deletion edit carries the post-update plan and both facts
all the way to the row writer and the two emitted events. -/
theorem relayLogged {j : B256} {extra authority prior oldRoot ptr : Nat} (fork : CoveredFork s.benvStat.fork)
    {f : Nat} (room : Room M f (1504+managerSpace)) (ht : cdw s 36 < 2^128)
    (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f) (key : KeyAt s M ptr 68) (fits : Fits s 68)
    (run : SFunc.Run prog s (St b (Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
        Nat.toB256 ptr :: Nat.toB256 (cdw s 36) :: tag :: j :: S) M G) t_202b_c101 (.returned d)) :
    let w := sto b s.currentTarget
    ∃ c, let v := sto c s.currentTarget
      let ctx := contextHash (domainWord s (v 1)) (cdw s 36) (writeHash s w) (oldEpoch s w) (newCount s w)
      let stamp := bindHash prior ctx authority extra
      Advanced s w v ∧ stamp ≠ 0 ∧ DatedFields s c d (cdw s 36) (keyWord s 68) stamp (oldEpoch s w) oldRoot ∧
      Space d.memory managerSpace ∧
      d.logs = b.logs ++ [installedLog s (Nat.toB256 stamp) (Nat.toB256 prior) (Nat.toB256 ctx)
        (Nat.toB256 authority) (Nat.toB256 extra),
        writtenLog s (Nat.toB256 (cdw s 36)) (Nat.toB256 stamp) (toU8 (editKeyBytes s))] := by
  obtain ⟨c,m,_,adv,logs,rem,keep,head,p⟩ := relayPrefix fork room ht lo outside key.generic fits.generic run
  obtain ⟨nz,write,left,events⟩ := registrationLogs fork rem ht (by omega) (by omega) head
    (by unfold epochAt; omega) (by rw [← adv.count]; omega) lo (by omega)
    (key.generic.transport keep lo outside) fits.generic (fun _ => cdw_lt ..) p
  rw [logs] at events
  exact ⟨c,adv.edit,nz,write,left,events⟩

end Blanc.Lift.FlatSafeOwner.Edit
