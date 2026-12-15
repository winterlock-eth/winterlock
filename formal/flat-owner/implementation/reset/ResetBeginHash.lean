import FlatV.ResetCopy
import FlatV.ConfigWrite

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f free G extra auth prior oldRoot : Nat}
  {tag : B256} {S : List B256}

def planHash (s : Sevm) :=
  Hk (be 32 (cdw s 36) ++ be 32 (cdw s 68) ++ be 32 (cdw s 100) ++ be 32 (cdw s 132))

def beginBase (s : Sevm) (w : Nat → Nat) (j : Nat) :=
  if j % 2^256 = 1 then planHash s
  else if j % 2^256 = 0 then put 0 64 (w 0) (cdw s 36) else w j

theorem PlanAt.kept {m : Mem} (plan : PlanAt s M f) (outside : f+128 ≤ free)
    (keep : Keeps M m free) : PlanAt s m f := by
  obtain ⟨lo,era,row,profile,material⟩ := plan
  exact ⟨lo,(keep f lo (by omega)).trans era,
    (keep (f+32) (by omega) (by omega)).trans row,
    (keep (f+64) (by omega) (by omega)).trans profile,
    (keep (f+96) (by omega) (by omega)).trans material⟩

theorem clear64 : 115792089237316195423570985008687907853269984665640564039439137263839420088320 =
    (2^(256-64)-1)*2^64 := by decide

theorem beginHash (fork : CoveredFork s.benvStat.fork)
    (room : Room M free (160+50000)) (outside : f+128 ≤ free) (plan : PlanAt s M f)
    (he : cdw s 36 < 2^64) (hr : cdw s 68 < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 extra :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
      Nat.toB256 f :: tag :: S) M G) t_1911_c137 (.returned d)) :
    ∃ c m gas, sto c s.currentTarget = beginBase s (sto b s.currentTarget) ∧ c.logs = b.logs ∧
      Room m (free+160) 50000 ∧ PlanAt s m f ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 1 :: Nat.toB256 32 :: Nat.toB256 64 ::
        Nat.toB256 (free+160) :: Nat.toB256 extra :: Nat.toB256 auth :: Nat.toB256 prior :: Nat.toB256 oldRoot ::
        Nat.toB256 f :: tag :: S) m gas) (tailAt 82 t_1911_c137) (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  have ⟨lo,era,row,profile,material⟩ := plan
  unfold mword at era row profile material
  obtain ⟨wf,fp,low,hi⟩ := room
  have p := run.cut
  walk 17 at p
  onorm at p
  rw [era] at p
  onorm at p
  rw [Config.packLow (sto_lt ..) he (by decide) clear64] at p
  simp only [List.set] at p
  walk 41 at p
  onorm at p
  simp only [read_snd,read_extend,fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_extend,read_write_disj,row,profile,material] at p
  onorm at p
  rw [Nat.and_comm, and128, Nat.mod_eq_of_lt hr, Nat.add_comm 64 free] at p
  walk 19 at p
  okec at p
  walk 4 at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  onorm at p
  have size : 2^256 + (free+160) - free = 2^256 + 160 := by omega
  simp only [Nat.reducePow] at size
  simp (disch := mem_disch) only [List.set,size,Nat.add_comm 160 free,Nat.add_comm 32 free,
    read_extend,read_write_word,read_write_disj,toB256_toU8_be,toNat_toB256',Nat.reduceMod,
    Nat.reducePow,read128,Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at p
  refine ⟨_,_,_,?_,by simp only [afterSstore_logs,afterSload_logs],⟨by mem_disch,?_,by omega,by omega⟩,plan.kept outside ?_,p⟩
  · funext j
    simp only [beginBase,sto_afterSstore,sto_afterSload,planHash,Nat.mod_eq_of_lt (Hk_lt _),
      Nat.mod_eq_of_lt (put_lt (sto_lt ..) he (by decide : 0+64 ≤ 256))]
    rfl
  · mem_simp
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Reset
