import FlatV.InitDomain
import FlatV.InitAdvance
import FlatV.InitRegister

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner FlatSafeOwner.Edit
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem relayFields {dest : Nat} {fields : Nat → Nat} {extra authority prior ptr : Nat} (fork : CoveredFork s.benvStat.fork)
    {f : Nat} (room : Room M f (576+(160+(608+15160)))) (ht : dest < 2^128)
    (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f) (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior ::
        Nat.toB256 0 :: Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) M G) t_04e0_c17 (.returned d)) :
    let w := sto b s.currentTarget
    ∃ c m g y, let v := sto c s.currentTarget
      let ctx := contextHash (domainWord s (v 1)) dest (installHash dest fields w)
        (epochAt dest w) (countAt dest w)
      let stamp := bindHash prior ctx authority extra
      c.logs = b.logs ∧
      HeadUpdate dest fields w v ∧
        v (installHead dest w+1) = put 64 64 (w (installHead dest w+1)) (countAt dest w) ∧
        Room m (f+1216) (128+15160) ∧ Keeps M m f ∧
        mword m (f+480+32) = Nat.toB256 (epochAt dest w) ∧ stamp ≠ 0 ∧
        SFunc.RunCut cert.prog s [] (St c (Nat.toB256 stamp :: y :: Nat.toB256 ctx :: Nat.toB256 (f+480) ::
          Nat.toB256 extra :: Nat.toB256 authority :: Nat.toB256 prior ::
          Nat.toB256 0 :: Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) m g) t_05da_c19 (.done (.returned d)) := by
  have p := run.cut
  have hS := fork.shanghaiOnwards
  ow at p
  obtain ⟨_,c,h,p⟩ := Member.call (k := 18) (by decide) rfl p
  have logs := Member.silent (k:=18) (by decide) rfl h
  obtain ⟨r,keep,stack,adv,full,head⟩ := Member.advanceFields (s := s) (n := 160+(608+15160)) fork room ht lo outside key fits h
  rw [St.self stack rfl] at p
  obtain ⟨m,_,rem,k,p⟩ := relayDomain (n := 608+15160) fork r p
  rw [show f+576+160 = f+736 by omega] at rem
  have head' : HeadAt m (f+480) (installHash dest fields (sto b s.currentTarget))
      (epochAt dest (sto b s.currentTarget)) (countAt dest (sto b s.currentTarget)) :=
    ⟨(k _ (by omega) (by omega)).trans head.digestWord,
     (k _ (by omega) (by omega)).trans head.epochWord,
     (k _ (by omega) (by omega)).trans head.countWord⟩
  obtain ⟨nz,post,mem,gas,y,same,silent,r',k',p⟩ := Member.register rem ht (by omega) head'
    (by unfold epochAt; omega) (by rw [← adv.count]; omega) p
  rw [show f+736+480 = f+1216 by omega] at r'
  have eq : sto post s.currentTarget = sto c s.currentTarget := by
    funext j
    rw [sto_of_stor (congrFun same),sto_afterSload]
  refine ⟨post,mem,gas,y,?_,?_,?_,r',keep.thenKeep (k.thenKeep k' (by omega)) (by omega),
    (k' _ (by omega) (by omega)).trans head'.epochWord,?_,?_⟩
  · rw [silent,afterSload_logs,logs]
  · rwa [eq]
  · rwa [eq]
  · rwa [eq]
  · rwa [eq]

end Blanc.Lift.Init.Member
