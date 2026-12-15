import FlatV.LiveCommitManager

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.Init.Member (hash_load hash_store)
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f n a k G : Nat} {S : List B256}

theorem extendBudget {d : Devm} {entry : SFunc} {g charged budget : Nat}
    (cost : G + charged ≤ g + budget)
    (tail : Reaches prog s d entry (CommitDone S g charged)) :
    Reaches prog s d entry (CommitDone S G budget) := by
  obtain ⟨o,⟨u,m,h,left,rfl⟩,done⟩ := tail
  exact ⟨_,⟨u,m,h,by omega,rfl⟩,done⟩

theorem commitStores {l ptr group z t : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f (1152+n)) (high : f+1152 ≤ 65536)
    (stack : S.length ≤ 10)
    (gas : 154000 ≤ G) (h : epochOf s b k + 1 < 2^64) (check : CheckAfter s b M f n a k) :
    Reaches prog s (St b
      (Nat.toB256 (epochOf s b k + 1) :: Nat.toB256 0 :: Nat.toB256 (k+1) ::
       Nat.toB256 (epochOf s b k) :: Nat.toB256 k :: Nat.toB256 a :: l :: ptr :: group :: z :: t :: S) M G)
      t_1240_c59 (CommitDone S G 154000) := by
  have push := fork.rules_push0
  fpay 4
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 90
  fwalk 8
  fby rx_exp rfl (by wroom)
  fwalk 13
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 7
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 12
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 9
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 9
  fwalk 3
  onorm
  have hx := sto_lt b s.currentTarget (k + 1)
  have diff : (k + 1) % 2^256 ≠ k % 2^256 := by omega
  have fit : 2^64 * (sto b s.currentTarget (k + 1) / 2^64) + (epochOf s b k + 1) < 2^256 := by omega
  have er := eraseCount hx h
  unfold clearCount at er
  simp only [insertEpoch hx h, sto_afterSstore, ite_eq_right diff, ↓reduceIte,
    Nat.mod_eq_of_lt fit,er]
  refine extendBudget ?_ (commitManager fork write room high stack (by omega) check ?_ ?_ ?_)
  · omega
  · have fit' : 2^128 * (sto b s.currentTarget (k + 1) / 2^128) + (epochOf s b k + 1) < 2^256 := by omega
    refine ⟨h,?_,?_,?_,?_,?_⟩
    all_goals
      simp only [epochOf] at h fit' ⊢
      simp only [sto_afterSload,sto_afterSstore,ite_eq_right (Ne.symm diff),↓reduceIte]
    all_goals try omega
    intro i hi hj
    rw [ite_eq_right hj,ite_eq_right hi,ite_eq_right hj]
  · intro i
    simp only [code_store,code_load]
  · intro i
    simp only [hash_store,hash_load]

end Blanc.Lift.FlatSafeOwner.Live
