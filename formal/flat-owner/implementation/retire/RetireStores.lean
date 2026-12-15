import FlatV.RetirePacking
import FlatV.RetireManager
import FlatV.EditLogFrame
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}

def groupRetiredLog (s : Sevm) (group epoch : Nat) : Log :=
  ⟨s.currentTarget,[Nat.toB256 0x4c1cf580b7d1bf3375535ce3c2c56582e0361bd4313306be7a3730758214bc20,
    Nat.toB256 group],(Nat.toB256 epoch).toBytes⟩

theorem finish {a : Nat} (ha : a < 2^128) (free : Space M managerSpace) {l ptr z t : B256} {k group : Nat}
    (fork : CoveredFork s.benvStat.fork) (h : epochOf s b k + 1 < 2^64)
    (p : SFunc.RunCut prog s [] (St b
      (Nat.toB256 (epochOf s b k + 1) :: Nat.toB256 0 :: Nat.toB256 (k+1) ::
       Nat.toB256 (epochOf s b k) :: Nat.toB256 k :: Nat.toB256 a :: l :: ptr :: Nat.toB256 group :: z :: t :: S) M G)
      t_1240_c59 (.done (.returned d))) : Effect s b d k ∧ Manager s d (Nat.toB256 a) ∧
       d.logs = b.logs ++ [groupRetiredLog s (group % 2^64) (epochOf s d k)] := by
  have hS := fork.shanghaiOnwards
  ow at p
  onorm at p

  have hx := sto_lt b s.currentTarget (k + 1)
  have diff : (k + 1) % 2^256 ≠ k % 2^256 := by omega
  have fit : 2^64 * (sto b s.currentTarget (k + 1) / 2^64) + (epochOf s b k + 1) < 2^256 := by omega
  have er := eraseCount hx h
  unfold clearCount at er
  simp only [insertEpoch hx h, sto_afterSstore, ite_eq_right diff, ↓reduceIte,
    Nat.mod_eq_of_lt fit, er] at p
  obtain ⟨after,Y,_,hs,len,⟨_,check⟩,_,p⟩ := capture (k := 90) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have passed := manager_check (n := 0) ha free fork check
  have eventLogs := Edit.silentCall (k := 90) (by decide) rfl check
  simp only [afterSstore_logs,afterSload_logs] at eventLogs
  refine ⟨?_,passed.1.transport ?_,?_⟩
  case refine_3 =>
    obtain ⟨f,wf,fp,lo,hi⟩ := passed.2
    have word {m : Mem} {x : B256} (wf : Mem.Wf m) :
        ((m.write f x.toBytes).read f 32).1 = x.toBytes :=
      read_write_self wf (B256.length_toBytes _).symm
    have len : (Nat.toB256 (32+f)-Nat.toB256 f).toNat = 32 := by rw [sub_eq,toNat_toB256']; omega
    have pos : (Nat.toB256 f).toNat = f := by rw [toNat_toB256']; omega
    have low : group % 2^256 % 2^64 = group % 2^64 := by omega
    simp only [Nat.reducePow] at low
    have append {addr : B256} {x : Log} {m : Mem} {gas : Nat} :
        (St ((afterSload s after addr).addLog x) S m gas).logs = after.logs ++ [x] := by
      change ((afterSload s after addr).addLog x).logs = _
      rw [Devm.addLog_logs,afterSload_logs]
    simp only [epochOf,sto_St,sto_addLog,sto_afterSload]
    onorm
    simp only [fp,mask64]
    onorm
    simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp]
    rw [pos,len,word (wf.extend 64 32),low,append,eventLogs]
    rfl
  swap
  · apply Eq.trans _ hs
    funext addr
    exact afterSload_getStor ..
  have reads := sto_of_stor (congrFun hs) s.currentTarget
  have fit' : 2^128 * (sto b s.currentTarget (k + 1) / 2^128) + (epochOf s b k + 1) < 2^256 := by omega
  refine ⟨h,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [epochOf] at h fit' ⊢
    simp only [sto_St, sto_addLog, sto_afterSload, reads, sto_afterSstore,
      epochOf, ite_eq_right (Ne.symm diff), ↓reduceIte]
  all_goals try omega
  intro i hi hj
  rw [ite_eq_right hj, ite_eq_right hi, ite_eq_right hj]
end Blanc.Lift.FlatSafeOwner
