import FlatV.RetirePacking
import FlatV.RetireManager
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}

theorem finish {a : Nat} (ha : a < 2^128) (free : Space M managerSpace) {l ptr z t group : B256} {k : Nat}
    (fork : CoveredFork s.benvStat.fork) (h : epochOf s b k + 1 < 2^64)
    (p : SFunc.RunCut prog s [] (St b
      (Nat.toB256 (epochOf s b k + 1) :: Nat.toB256 0 :: Nat.toB256 (k+1) ::
       Nat.toB256 (epochOf s b k) :: Nat.toB256 k :: Nat.toB256 a :: l :: ptr :: group :: z :: t :: S) M G)
      t_1163_c57 (.done (.returned d))) : Effect s b d k ∧ Manager s d (Nat.toB256 a) := by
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
  obtain ⟨after,Y,_,hs,len,⟨_,check⟩,_,p⟩ := capture (k := 89) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have passed := manager_check (n := 0) ha free fork check
  refine ⟨?_,passed.1.transport ?_⟩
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
