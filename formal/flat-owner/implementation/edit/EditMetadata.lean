import FlatV.EditDate

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {S : List B256} {M : Mem} {G k ptr : Nat}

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

theorem metadataWritten {a hp c t e h j : B256} {q stamp era epoch target oldRoot : Nat}
    {fields : Nat → Nat} (size : target < 2^128) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ q+128) (key : MemoryKey M ptr fields) (fits : Widths fields) (fork : CoveredFork s.benvStat.fork)
    (room : Room M (q+128) (160+managerSpace)) (stampBound : stamp < 2^256) (eraBound : era < 2^64)
    (epochBound : epoch < 2^64) (info : MetaAt M q stamp era epoch)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 k :: Nat.toB256 ptr :: Nat.toB256 k :: Nat.toB256 q ::
        Nat.toB256 stamp :: a :: hp :: c :: t :: e :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: h :: j :: S) M G)
      metadata (.done (.returned d))) : ∃ z, MetaWritten s b z k stamp era epoch ∧
      DateWrite s z d target stamp oldRoot ∧ Space d.memory managerSpace ∧
      d.logs = b.logs ++ [installedLog s (Nat.toB256 stamp) e a t c,writtenLog s (Nat.toB256 target) (Nat.toB256 stamp) (toU8 (fieldBytes fields))] := by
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
  obtain ⟨date,space,logs⟩ := datedLogs (M := (((M.extend (q+32) 32).extend (q+64) 32).extend (q+96) 32)) (f := q+128) fork (by
    obtain ⟨wf,fp,lo,hi⟩ := room
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) lower outside ⟨key.id,key.material,key.account,key.first,key.depth,key.mask⟩ fits size p
  simp only [afterSstore_logs,afterSload_logs] at logs
  refine ⟨_,?_,date,space,logs⟩
  have ne : (k+3)%2^256 ≠ (k+4)%2^256 := by omega
  constructor

  · simp only [Nat.add_comm 4 k,Nat.add_comm 3 k,sto_afterSstore,sto_afterSload,ite_eq_right ne,
      ↓reduceIte,Nat.mod_eq_of_lt stampBound]

  · simp only [Nat.add_comm 4 k,sto_afterSstore,↓reduceIte,put]
    omega

  · simp only [Nat.add_comm 4 k,sto_afterSstore,↓reduceIte,put]
    omega
  · intro j n3 n4

    simp only [Nat.add_comm 4 k,Nat.add_comm 3 k,sto_afterSstore,sto_afterSload,
      ite_eq_right n3,ite_eq_right n4]

end Blanc.Lift.FlatSafeOwner.Edit
