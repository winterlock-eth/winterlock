import FlatV.InitRowEvents
import FlatV.InitRowFields

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Edit (MetaAt MetaWritten put put_lt insert)
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {S : List B256} {M : Mem} {G k ptr : Nat}

def registrationEvents (s : Sevm) (stamp context acceptance authority prior target : B256)
    (fields : Nat → Nat) : List Log :=
  [Edit.installedLog s stamp prior context authority acceptance,
    Edit.writtenLog s target stamp (toU8 (Edit.fieldBytes fields))]

theorem metadataWritten {x a hp c t e v h : B256} {fields : Nat → Nat} {q stamp era epoch : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M (q+128) 15000) (outside : ptr+192 ≤ q+128)
    (key : Edit.MemoryKey M ptr fields) (fits : Edit.Widths fields)
    (stampBound : stamp < 2^256) (eraBound : era < 2^64)
    (epochBound : epoch < 2^64) (info : MetaAt M q stamp era epoch)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 k :: Nat.toB256 ptr :: Nat.toB256 k :: Nat.toB256 q ::
        x :: a :: hp :: c :: t :: e :: Nat.toB256 ptr :: v :: h :: S) M G)
      metadata (.done (.returned d))) : MetaWritten s b d k stamp era epoch ∧ d.stack = S ∧
        Space d.memory 15000 ∧ sto d s.currentTarget (k+4) =
          put 64 64 (put 0 64 (sto b s.currentTarget (k+4)) era) epoch ∧
        d.logs = b.logs ++ registrationEvents s x a c t e v fields := by
  have bound : q+128 < 2^256 := by have := room.high; omega
  have hS := fork.shanghaiOnwards
  walk 78 at p
  onorm at p
  obtain ⟨stampRead,eraRead,epochRead⟩ := info
  rw [constructorMask64] at p
  unfold mword at stampRead eraRead epochRead
  simp only [read_snd,read_extend,stampRead,eraRead,epochRead] at p
  rw [insert (m := 18446744073709551615) (shift := 0) (i := 0) (n := 64) (sto_lt ..) eraBound
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at p
  rw [insert (m := 18446744073709551615) (shift := 8) (i := 64) (n := 64) (sto_lt ..) epochBound
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at p
  obtain ⟨same,stk,left,payload,events,bytes⟩ := eventRoom (f := q+128) (by
    obtain ⟨wf,fp,lo,hi⟩ := room
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) p
  have ne : (k+3)%2^256 ≠ (k+4)%2^256 := by omega
  have full : sto d s.currentTarget (k+4) =
      put 64 64 (put 0 64 (sto b s.currentTarget (k+4)) era) epoch := by
    rw [sto_of_stor (congrFun same)]
    simp only [Nat.add_comm 4 k,Nat.add_comm 3 k,sto_afterSstore,
      ite_eq_right (Ne.symm ne),↓reduceIte,
      Nat.mod_eq_of_lt (put_lt (put_lt (sto_lt ..) eraBound (by decide : 0+64 ≤ 256)) epochBound (by decide : 64+64 ≤ 256)),
      Nat.mod_eq_of_lt (put_lt (sto_lt ..) eraBound (by decide : 0+64 ≤ 256))]
  have emitted := bytes (i:=ptr) (fields:=fields) rfl outside
    ⟨key.id,key.material,key.account,key.first,key.depth,key.mask⟩ fits
  simp only [emitted,afterSstore_logs,afterSload_logs] at events
  refine ⟨?_,stk,left,full,events⟩
  constructor
  · rw [sto_of_stor (congrFun same)]
    simp only [Nat.add_comm 4 k,Nat.add_comm 3 k,sto_afterSstore,sto_afterSload,ite_eq_right ne,
      ↓reduceIte,Nat.mod_eq_of_lt stampBound]
  · rw [full]
    simp only [put]
    omega
  · rw [full]
    simp only [put]
    omega
  · intro j n3 n4
    rw [sto_of_stor (congrFun same)]
    simp only [Nat.add_comm 4 k,Nat.add_comm 3 k,sto_afterSstore,sto_afterSload,
      ite_eq_right n3,ite_eq_right n4]

end Blanc.Lift.Init.Member
