import FlatV.InitBeginHash
import FlatV.InitBeginRoot

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct)
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {tag : B256}
    {S : List B256} {p : Profile}

/-- From the six stored profile words, write the first era, plan digest
and admission, then construct the manager key used to initialize row zero. -/
theorem beginPlan (fork : CoveredFork s.benvStat.fork) (room : Room M 1088 99872)
    (plan : Plan M (profileHash p) pk) (stored : Staged s b p pk 10) (dis : Distinct s p pk)
    (run : SFunc.Run prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) t_0359_c13 (.returned d)) :
    ∃ c m gas, Staged s c p pk 7 ∧ Room m 1632 99328 ∧ Edit.MemoryKey m 1440 (initialFields (profileHash p) pk) ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 1440 :: Nat.toB256 0 :: Nat.toB256 1239 ::
        Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) m gas) t_04cf_c16 (.done (.returned d)) := by
  obtain ⟨c,m,_,st,⟨wf,fp,_,_⟩,atM,q⟩ := beginHash fork room plan stored dis run
  have ⟨_,row,profile,_⟩ := atM
  unfold mword at row profile
  have hS := fork.shanghaiOnwards
  have era : sto c s.currentTarget 0 = 1 := st 0
  have zero := st.fresh (n := 7) (j := FlatSafeOwner.mapSlot (profileHash p) 5) (x := 1) dis rfl
  walk 15 at q
  okec at q
  walk 20 at q
  onorm at q
  simp only [List.set,read_snd,profile,FlatSafeOwner.scratch,era,zero] at q
  onorm at q
  simp only [lowBit] at q
  walk 40 at q
  onorm at q
  mem_simp at q
  rw [fp] at q
  onorm at q
  mem_simp at q
  rw [row,fp] at q
  have go := initialKey (q := q) (id := profileHash p) (pk := pk)
  obtain ⟨_,_,left,key,q⟩ := go ⟨by mem_disch,by mem_simp; exact fp,by decide,by decide⟩
    (atM.kept (free := 1248) (by decide) (by intro i l u; unfold mword; mem_simp))
  refine ⟨_,_,_,st.add (n := 7) (j := FlatSafeOwner.mapSlot (profileHash p) 5) (x := 1) rfl ?_,left,key,q⟩
  intro i
  simp only [sto_addLog,sto_afterSload,sto_afterSstore]
  rfl

end Blanc.Lift.Init.Member
