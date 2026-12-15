import FlatV.EditEvents

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {S : List B256} {M : Mem} {G k ptr : Nat}

private theorem eventSame (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] b events (.done (.returned d))) : d.getStor = b.getStor := by
  obtain ⟨t,h,path⟩ := Routes.trace fork (by decide +kernel : Routes.safe events = true) p.uncut
  rw [show Routes.scan events = [[]] by decide +kernel] at h
  simp only [List.mem_singleton] at h
  subst t
  exact path.readOnly (by decide)

structure MetaAt (m : Mem) (q stamp era epoch : Nat) : Prop where
  stampWord : mword m (q+32) = Nat.toB256 stamp
  eraWord : mword m (q+64) = Nat.toB256 era
  epochWord : mword m (q+96) = Nat.toB256 epoch

theorem MetaAt.kept {m : Mem} {q stamp era epoch : Nat}
    (h : MetaAt M q stamp era epoch) (same : m.data = M.data) : MetaAt m q stamp era epoch := by
  obtain ⟨x,y,z⟩ := h
  constructor <;> unfold mword Mem.read <;> rw [same]
  · exact x
  · exact y
  · exact z

structure MetaWritten (s : Sevm) (b d : Devm) (k stamp era epoch : Nat) : Prop where
  stampWord : sto d s.currentTarget (k+3) = stamp
  eraWord : sto d s.currentTarget (k+4) % 2^64 = era
  epochWord : sto d s.currentTarget (k+4) / 2^64 % 2^64 = epoch
  other : ∀ j, j%2^256 ≠ (k+3)%2^256 → j%2^256 ≠ (k+4)%2^256 →
    sto d s.currentTarget j = sto b s.currentTarget j

theorem metadataWritten {x a hp c t e v h j : B256} {q stamp era epoch : Nat}
    {fields : Nat → Nat} (outside : ptr+192 ≤ q+128) (key : MemoryKey M ptr fields) (fits : Widths fields) (fork : CoveredFork s.benvStat.fork)
    (room : Room M (q+128) managerSpace) (stampBound : stamp < 2^256) (eraBound : era < 2^64)
    (epochBound : epoch < 2^64) (info : MetaAt M q stamp era epoch)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 k :: Nat.toB256 ptr :: Nat.toB256 k :: Nat.toB256 q ::
        x :: a :: hp :: c :: t :: e :: Nat.toB256 ptr :: v :: h :: j :: S) M G)
      metadata (.done (.returned d))) : MetaWritten s b d k stamp era epoch ∧ Space d.memory managerSpace ∧
      d.logs = b.logs ++ [installedLog s x e a t c,writtenLog s v x (toU8 (fieldBytes fields))] := by
  have bound : q+128 < 2^256 := by have := room.high; omega
  have hS := fork.shanghaiOnwards
  walk 62 at p
  onorm at p
  obtain ⟨stampRead,eraRead,epochRead⟩ := info
  unfold mword at stampRead eraRead epochRead
  simp only [read_snd,read_extend,stampRead,eraRead,epochRead] at p
  rw [insert (m := 18446744073709551615) (shift := 0) (i := 0) (n := 64) (sto_lt ..) eraBound
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at p
  rw [insert (m := 18446744073709551615) (shift := 8) (i := 64) (n := 64) (sto_lt ..) epochBound
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at p
  have same := eventSame fork p
  obtain ⟨space,payload,logs,encoded⟩ := eventLogs (f := q+128) (by
    obtain ⟨wf,fp,lo,hi⟩ := room
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) p
  refine ⟨?_,space,?_⟩
  case refine_2 =>
    have data := encoded (fields := fields) rfl outside
      ⟨key.id,key.material,key.account,key.first,key.depth,key.mask⟩ fits
    simp only [data,afterSstore_logs,afterSload_logs] at logs
    exact logs
  have ne : (k+3)%2^256 ≠ (k+4)%2^256 := by omega
  constructor
  · rw [sto_of_stor (congrFun same),sto_St]
    simp only [Nat.add_comm 4 k,Nat.add_comm 3 k,sto_afterSstore,sto_afterSload,ite_eq_right ne,
      ↓reduceIte,Nat.mod_eq_of_lt stampBound]
  · rw [sto_of_stor (congrFun same),sto_St]
    simp only [Nat.add_comm 4 k,sto_afterSstore,↓reduceIte,put]
    omega
  · rw [sto_of_stor (congrFun same),sto_St]
    simp only [Nat.add_comm 4 k,sto_afterSstore,↓reduceIte,put]
    omega
  · intro j n3 n4
    rw [sto_of_stor (congrFun same),sto_St]
    simp only [Nat.add_comm 4 k,Nat.add_comm 3 k,sto_afterSstore,sto_afterSload,
      ite_eq_right n3,ite_eq_right n4]

end Blanc.Lift.FlatSafeOwner.Edit
