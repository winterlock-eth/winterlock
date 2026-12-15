import FlatV.EditRegister
import FlatV.EditAdvance

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem relayDomain {f n : Nat} {hp : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (160+n))
    (p : SFunc.RunCut prog s [] (St b (hp :: Nat.toB256 0 :: S) M G) t_1f5e_c100 (.done (.returned d))) :
    ∃ m gas, Room m (f+160) n ∧ Keeps M m f ∧ SFunc.RunCut prog s [] (St (afterSload s b (Nat.toB256 1))
      (Nat.toB256 (domainWord s (sto b s.currentTarget 1)) :: Nat.toB256 0 :: hp :: S)
      m gas) t_1fc7_c143 (.done (.returned d)) := by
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

/-- Registration binds the post-update domain and new group head to both facts. -/
theorem relayFields {dest : Nat} {fields : Nat → Nat} {extra authority prior ptr : Nat} (fork : CoveredFork s.benvStat.fork)
    {f : Nat} (room : Room M f (1344+managerSpace)) (ht : dest < 2^128)
    (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f) (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run prog s (St b (Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior ::
        Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) M G) t_1f53_c100 (.returned d)) :
    let w := sto b s.currentTarget
    ∃ c m g y a, let v := sto c s.currentTarget
      let stamp := bindHash prior (contextHash (domainWord s (v 1)) (dest)
        (installHash dest fields w) (epochAt dest w) (countAt dest w)) authority extra
      HeadUpdate dest fields w v ∧ Room m (f+1216) (128+managerSpace) ∧ Keeps M m f ∧
        mword m (f+480+32) = Nat.toB256 (epochAt dest w) ∧ stamp ≠ 0 ∧
        SFunc.RunCut prog s [] (St c (Nat.toB256 stamp :: y :: a :: Nat.toB256 (f+480) ::
          Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior ::
          Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) m g) t_2018_c143 (.done (.returned d)) := by
  have p := run.cut
  have hS := fork.shanghaiOnwards
  ow at p
  obtain ⟨_,c,h,p⟩ := call (k := 97) (by decide) rfl p
  obtain ⟨r,keep,stack,adv,head⟩ := advanceFields (n := 768+managerSpace) fork room ht lo outside key fits h
  rw [St.self stack rfl] at p
  obtain ⟨m,_,rem,k,p⟩ := relayDomain (n := 608+managerSpace) fork r p
  rw [show f+576+160 = f+736 by omega] at rem
  have head' : HeadAt m (f+480) (installHash dest fields (sto b s.currentTarget))
      (epochAt dest (sto b s.currentTarget)) (countAt dest (sto b s.currentTarget)) :=
    ⟨(k _ (by omega) (by omega)).trans head.digestWord,
     (k _ (by omega) (by omega)).trans head.epochWord,
     (k _ (by omega) (by omega)).trans head.countWord⟩
  obtain ⟨nz,post,mem,gas,y,same,_,r',k',p⟩ := register rem ht (by omega) head'
    (by unfold epochAt; omega) (by rw [← adv.count]; omega) p
  rw [show f+736+480 = f+1216 by omega] at r'
  have eq : sto post s.currentTarget = sto c s.currentTarget := by
    funext j
    rw [sto_of_stor (congrFun same),sto_afterSload]
  refine ⟨post,mem,gas,y,
    Nat.toB256 (contextHash (domainWord s (sto c s.currentTarget 1)) dest
      (installHash dest fields (sto b s.currentTarget)) (epochAt dest (sto b s.currentTarget))
      (countAt dest (sto b s.currentTarget))),?_,r',keep.thenKeep (k.thenKeep k' (by omega)) (by omega),
    (k' _ (by omega) (by omega)).trans head'.epochWord,?_,?_⟩
  · rw [eq]; exact adv
  · rw [eq]; exact nz
  · rw [eq]; exact p

theorem relay {extra authority prior ptr : Nat} (fork : CoveredFork s.benvStat.fork)
    {f : Nat} (room : Room M f (1344+managerSpace)) (ht : cdw s 36 < 2^128)
    (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f) (key : KeyAt s M ptr 68) (fits : Fits s 68)
    (run : SFunc.Run prog s (St b (Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior ::
        Nat.toB256 ptr :: Nat.toB256 (cdw s 36) :: tag :: S) M G) t_1f53_c100 (.returned d)) :
    let w := sto b s.currentTarget
    ∃ c m g y a, let v := sto c s.currentTarget
      let stamp := bindHash prior (contextHash (domainWord s (v 1)) (cdw s 36)
        (writeHash s w) (oldEpoch s w) (newCount s w)) authority extra
      Advanced s w v ∧ Room m (f+1216) (128+managerSpace) ∧ Keeps M m f ∧
        mword m (f+480+32) = Nat.toB256 (oldEpoch s w) ∧ stamp ≠ 0 ∧
        SFunc.RunCut prog s [] (St c (Nat.toB256 stamp :: y :: a :: Nat.toB256 (f+480) ::
          Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior ::
          Nat.toB256 ptr :: Nat.toB256 (cdw s 36) :: tag :: S) m g) t_2018_c143 (.done (.returned d)) := by
  obtain ⟨c,m,g,y,a,h,space,keep,epoch,nz,p⟩ := relayFields fork room ht lo outside key.generic fits.generic run
  exact ⟨c,m,g,y,a,h.edit,space,keep,epoch,nz,p⟩

end Blanc.Lift.FlatSafeOwner.Edit
