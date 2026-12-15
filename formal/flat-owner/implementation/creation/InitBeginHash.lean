import FlatV.InitStorage
import FlatV.InitPlan

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (cells Distinct planWord)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G id pk : Nat} {tag : B256}
    {S : List B256} {p : Profile}

theorem Plan.kept {m : Mem} {free : Nat} (plan : Plan M id pk)
    (out : 960 ≤ free) (keep : Keeps M m free) : Plan m id pk :=
  ⟨(keep 832 (by decide) (by omega)).trans plan.era,
   (keep 864 (by decide) (by omega)).trans plan.row,
   (keep 896 (by decide) (by omega)).trans plan.profile,
   (keep 928 (by decide) (by omega)).trans plan.material⟩

def Staged (s : Sevm) (b : Devm) (p : Profile) (pk n : Nat) : Prop :=
  ∀ j, words s b j = (((cells s p pk).drop n).lookup (j % 2^256)).getD 0

theorem Staged.fresh {n j x : Nat} (prior : Staged s b p pk (n+1)) (dis : Distinct s p pk)
    (entry : (cells s p pk).drop n = (j % 2^256,x) :: (cells s p pk).drop (n+1)) :
    sto b s.currentTarget j = 0 := by
  have nd : (((cells s p pk).drop n).map Prod.fst).Nodup := by
    rw [List.map_drop]
    exact List.Pairwise.drop dis
  rw [entry,List.map_cons,List.nodup_cons] at nd
  have empty : ((cells s p pk).drop (n+1)).lookup (j % 2^256) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro a h
    exact bne_iff_ne.mpr (fun eq => nd.1 (List.mem_map.mpr ⟨a,h,eq.symm⟩))
  exact (prior j).trans (by rw [empty]; rfl)

theorem Staged.add {n j x : Nat} (prior : Staged s b p pk (n+1))
    (entry : (cells s p pk).drop n = (j % 2^256,x) :: (cells s p pk).drop (n+1))
    (write : ∀ i, sto d s.currentTarget i =
      if i % 2^256 = j % 2^256 then x else sto b s.currentTarget i) : Staged s d p pk n := by
  intro i
  rw [entry,List.lookup_cons]
  change sto d s.currentTarget i = _
  rw [write]
  by_cases eq : i % 2^256 = j % 2^256
  · simp only [eq,beq_self_eq_true,Option.getD,↓reduceIte]
  rw [beq_eq_false_iff_ne.mpr eq,ite_eq_right eq]
  exact prior i

theorem lowBit (x : B256) : (Nat.toB256 1 ||| x &&& Nat.toB256 0) = Nat.toB256 1 := by
  apply B256.toNat_inj
  rw [B256.toNat_or,B256.toNat_and]
  simp [toNat_toB256']

private theorem firstEra (fork : CoveredFork s.benvStat.fork) (room : Room M 1088 99872)
    (plan : Plan M (profileHash p) pk) (stored : Staged s b p pk 11) (dis : Distinct s p pk)
    (run : SFunc.Run prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) t_035a_c13 (.returned d)) :
    ∃ c m gas, c.logs = b.logs ∧ Staged s c p pk 10 ∧ Room m 1088 99872 ∧ Plan m (profileHash p) pk ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 1 :: Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) m gas)
          (tailAt 26 t_035a_c13) (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  have era := plan.era
  unfold mword at era
  have zero := stored.fresh (n := 10) (j := 0) (x := 1) dis rfl
  obtain ⟨wf,fp,_,_⟩ := room
  have q := run.cut
  walk 26 at q
  onorm at q
  rw [era,zero] at q
  onorm at q
  simp only [lowBit,List.set] at q
  refine ⟨_,(M.read 832 32).2,_,?_,stored.add (n := 10) (j := 0) (x := 1) rfl ?_,⟨by mem_disch,fp,by decide,by decide⟩,
    plan.kept (free := 1088) (by decide) (fun _ _ _ => rfl),q⟩
  · rw [afterSstore_logs,afterSload_logs]
  intro i
  rw [sto_afterSstore,sto_afterSload]
  rfl

theorem beginHash (fork : CoveredFork s.benvStat.fork) (room : Room M 1088 99872)
    (plan : Plan M (profileHash p) pk) (stored : Staged s b p pk 11) (dis : Distinct s p pk)
    (run : SFunc.Run prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) t_035a_c13 (.returned d)) :
    ∃ c m gas, c.logs = b.logs ∧ Staged s c p pk 9 ∧ Room m 1248 99712 ∧ Plan m (profileHash p) pk ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 1 :: Nat.toB256 32 :: Nat.toB256 64 ::
        Nat.toB256 1248 :: Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) m gas)
          (tailAt 96 t_035a_c13) (.done (.returned d)) := by
  obtain ⟨c,m,_,logs,st,⟨wf,fp,_,_⟩,atM,q⟩ := firstEra fork room plan stored dis run
  have ⟨_,row,profile,material⟩ := atM
  unfold mword at row profile material
  have hS := fork.shanghaiOnwards
  walk 45 at q
  onorm at q
  simp only [read_snd,fp] at q
  onorm at q
  simp (disch := mem_disch) only [read_extend,read_write_disj,row,profile,material] at q
  onorm at q
  walk 20 at q
  okec at q
  walk 4 at q
  onorm at q
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at q
  onorm at q

  rw [show (Nat.toB256 115792089237316195423570985008687907853269984665640564039457584007913129640096 +
      ~~~Nat.toB256 31) = Nat.toB256 128 by decide +kernel] at q
  simp (disch := mem_disch) only [List.set,read_extend,read_write_word,read_write_disj,toB256_toU8_be,
    toNat_toB256',Nat.reduceMod,Nat.reducePow,read128,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at q
  refine ⟨_,_,_,?_,st.add (n := 9) (j := 1) (x := planWord (firstPlan (profileHash p) pk)) rfl ?_,
    ⟨by mem_disch,?_,by decide,by decide⟩,atM.kept (free := 1088) (by decide) ?_,q⟩
  · rw [afterSstore_logs,logs]
  · intro j
    rw [sto_afterSstore,Nat.mod_eq_of_lt (Hk_lt _)]
    simp only [planWord,firstPlan,rowId,Nat.zero_mul,Nat.zero_add]
  · mem_simp
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.Init.Member
