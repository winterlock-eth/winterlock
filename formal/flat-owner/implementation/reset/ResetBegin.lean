import FlatV.ResetBeginHash

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {f free G extra auth prior oldRoot : Nat}
  {tag : B256} {S : List B256}

/-- Admission preserves the high bits read after the era and plan writes.
This describes the actual order even if effective storage slots alias. -/
def beginWords (s : Sevm) (w : Nat → Nat) (j : Nat) :=
  let k := mapSlot (cdw s 100) 5
  let w' := beginBase s w
  if j % 2^256 = k % 2^256 then put 0 64 (w' k) (cdw s 36) else w' j

/-- The compiler reads back era and plan after writing the admission. -/
def beginEvents (s : Sevm) (era plan : Nat) : List Log :=
  [⟨s.currentTarget,[Nat.toB256 0xd7dbb31a1df452c1fdd44be0ec191629e7a6085e517f6752003b02e3be28d639,
      Nat.toB256 era,Nat.toB256 plan],[]⟩,
   ⟨s.currentTarget,[Nat.toB256 0xb7721e1c0852071bdcdd95e30196992e6e6e52625ec32e4b8c43ef956f5135a7,
      Nat.toB256 (cdw s 100)],(Nat.toB256 1).toBytes⟩]

theorem beginPlan (fork : CoveredFork s.benvStat.fork)
    (room : Room M free (160+50000)) (outside : f+128 ≤ free) (plan : PlanAt s M f)
    (he : cdw s 36 < 2^64) (hr : cdw s 68 < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 extra :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
      Nat.toB256 f :: tag :: S) M G) t_1911_c137 (.returned d)) :
    ∃ c m gas, sto c s.currentTarget = beginWords s (sto b s.currentTarget) ∧
      c.logs = b.logs ++ beginEvents s (sto c s.currentTarget 0 % 2^64) (sto c s.currentTarget 1) ∧
      Room m (free+160) 50000 ∧ PlanAt s m f ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 f :: Nat.toB256 6879 :: Nat.toB256 (cdw s 68) ::
        Nat.toB256 5523 :: Nat.toB256 extra :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
        Nat.toB256 f :: tag :: S) m gas) (tailAt 148 t_1911_c137) (.done (.returned d)) := by
  obtain ⟨c,m,_,write,logs,⟨wf,fp,low,hi⟩,atM,p⟩ := beginHash fork room outside plan he hr run
  have ⟨lo,_,row,profile,_⟩ := atM
  unfold mword at row profile
  have hS := fork.shanghaiOnwards
  have era : sto c s.currentTarget 0 % 2^64 = cdw s 36 := by
    rw [write]
    simp only [beginBase,Nat.zero_mod,Nat.zero_ne_one,↓reduceIte,put,Nat.zero_add,
      Nat.pow_zero,Nat.one_mul,Nat.mod_one,Nat.add_zero,Nat.reducePow,Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt he
  walk 15 at p
  okec at p
  walk 11 at p
  onorm at p
  simp only [List.set,read_snd,Nat.add_comm 64 f,profile,scratch] at p
  rw [mask64,era] at p
  rw [Config.packLow (sto_lt ..) he (by decide) clear64] at p
  walk 39 at p
  onorm at p
  mem_simp at p
  simp only [fp,Nat.add_comm 32 f] at p
  onorm at p
  mem_simp at p
  rw [row,fp] at p
  refine ⟨_,_,_,?_,?_,⟨by mem_disch,?_,low,hi⟩,atM.kept outside ?_,p⟩
  · funext j
    simp only [sto_addLog,sto_afterSload,sto_afterSstore,
      Nat.mod_eq_of_lt (put_lt (sto_lt ..) he (by decide : 0+64 ≤ 256))]
    rw [write]
    rfl
  · have word {m : Mem} (wf : Mem.Wf m) :
        ((m.write (free+160) (Nat.toB256 1).toBytes).read (free+160) 32).1 = (Nat.toB256 1).toBytes :=
      read_write_self wf (B256.length_toBytes _).symm
    have ptr : (Nat.toB256 (free+160)).toNat = free+160 := by rw [toNat_toB256']; omega
    have len : (Nat.toB256 (32+(free+160))-Nat.toB256 (free+160)).toNat = 32 := by
      rw [sub_eq,toNat_toB256']; omega
    simp (disch := mem_disch) only [Devm.addLog_logs,afterSstore_logs,afterSload_logs,logs,
      sto_addLog,sto_afterSload,profile,mask64,ptr,len,word,List.append_assoc]
    rfl
  · mem_simp
    exact fp
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Reset
