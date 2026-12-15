import FlatV.InitBeginHash
import FlatV.InitBeginRoot

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct)
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {tag : B256}
    {S : List B256} {p : Profile}

/-- The compiler emits Reset(uint64,bytes32) followed by Configured(bytes32,bool). -/
def firstAdmission (s : Sevm) (p : Profile) (pk : Nat) : List Log :=
  [⟨s.currentTarget,[Nat.toB256 0xd7dbb31a1df452c1fdd44be0ec191629e7a6085e517f6752003b02e3be28d639,
      Nat.toB256 1,Nat.toB256 (FlatSafeOwner.Init.planWord (firstPlan (profileHash p) pk))],[]⟩,
   ⟨s.currentTarget,[Nat.toB256 0xb7721e1c0852071bdcdd95e30196992e6e6e52625ec32e4b8c43ef956f5135a7,
      Nat.toB256 (profileHash p)],(Nat.toB256 1).toBytes⟩]

/-- From the six stored profile words, write the first era, plan digest
and admission, then construct the manager key used to initialize row zero. -/
theorem beginPlan (fork : CoveredFork s.benvStat.fork) (room : Room M 1088 99872)
    (plan : Plan M (profileHash p) pk) (stored : Staged s b p pk 11) (dis : Distinct s p pk)
    (run : SFunc.Run prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) t_035a_c13 (.returned d)) :
    ∃ c m gas, c.logs = b.logs ++ firstAdmission s p pk ∧
      Staged s c p pk 8 ∧ Room m 1632 99328 ∧ Edit.MemoryKey m 1440 (initialFields (profileHash p) pk) ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 1440 :: Nat.toB256 0 :: Nat.toB256 1241 ::
        Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) m gas) t_04d0_c16 (.done (.returned d)) := by
  obtain ⟨c,m,_,logs,st,⟨wf,fp,_,_⟩,atM,q⟩ := beginHash fork room plan stored dis run
  have ⟨_,row,profile,_⟩ := atM
  unfold mword at row profile
  have hS := fork.shanghaiOnwards
  have era : sto c s.currentTarget 0 = 1 := st 0
  have zero := st.fresh (n := 8) (j := FlatSafeOwner.mapSlot (profileHash p) 5) (x := 1) dis rfl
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
  refine ⟨_,_,_,?_,st.add (n := 8) (j := FlatSafeOwner.mapSlot (profileHash p) 5) (x := 1) rfl ?_,left,key,q⟩
  · have planAt : sto c s.currentTarget 1 =
        FlatSafeOwner.Init.planWord (firstPlan (profileHash p) pk) := st 1
    let slot := FlatSafeOwner.mapSlot (profileHash p) 5
    have nd : (((FlatSafeOwner.Init.cells s p pk).drop 8).map Prod.fst).Nodup := by
      rw [List.map_drop]
      exact List.Pairwise.drop dis
    change List.Nodup (slot % 2^256 :: 1 :: 0 ::
      ((FlatSafeOwner.Init.cells s p pk).drop 11).map Prod.fst) at nd
    have h0 : 0%2^256 ≠ slot % 2^256 := by
      intro eq
      apply (List.nodup_cons.mp nd).1
      rw [← eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have h1 : 1%2^256 ≠ slot % 2^256 := by
      intro eq
      apply (List.nodup_cons.mp nd).1
      rw [← eq]
      exact List.mem_cons_self
    have payload {m : Mem} (wf : Mem.Wf m) :
        ((m.write 1248 (Nat.toB256 1).toBytes).read 1248 32).1 = (Nat.toB256 1).toBytes :=
      read_write_self wf (B256.length_toBytes _).symm
    unfold slot at h0 h1
    rw [← logs]
    simp (disch := mem_disch) only [Devm.addLog_logs,afterSstore_logs,afterSload_logs,
      sto_afterSstore,sto_afterSload,ite_eq_right h0,ite_eq_right h1,era,planAt,profile,
      show (Nat.toB256 1248).toNat = 1248 from rfl,
      show (Nat.toB256 1280 - Nat.toB256 1248).toNat = 32 from rfl,payload,List.append_assoc]
    rfl
  intro i
  simp only [sto_addLog,sto_afterSload,sto_afterSstore]
  rfl

end Blanc.Lift.Init.Member
