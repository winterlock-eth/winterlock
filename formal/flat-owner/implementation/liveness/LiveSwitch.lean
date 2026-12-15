import OwnerEvm.Fwd

/-! A forward certificate for Solidity's selector tree. The only output is
the chosen program entry and its exact gas cost, excluding the entry's own
JUMPDEST. An unrecognised node cannot certify a route. -/
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000

def route (w : B256) (k : Nat) : Nat → SFunc → Nat → Bool
  | 0, _, _ => false
  | n+1, .dest f, c => decide (1 ≤ c) && route w k n f (c-1)
  | n+1, .next (.reg (.dup i)) (.next (.push (x::xs) _)
      (.next (.reg .gt) (.next (.push (_::_) _) (.branch f g)))), c =>
    decide (i = 0) && decide (22 ≤ c) &&
      route w k n (if B256.gtCheck (Bytes.toB256 (x::xs)) w = 0 then f else g) (c-22)
  | n+1, .next (.reg (.dup i)) (.next (.push (x::xs) _)
      (.next (.reg .eq) (.next (.push (_::_) _) (.branchTo f j)))), c =>
    decide (i = 0) && decide (22 ≤ c) &&
      if B256.eqCheck (Bytes.toB256 (x::xs)) w = 0 then route w k n f (c-22)
      else decide (j = k) && decide (c = 22)
  | _, _, _ => false

variable {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {G n k c : Nat}
    {f g : SFunc} {w : B256} {o : Outcome}

theorem routed (ok : route w k n f c = true) (target : fs[k]? = some g)
    (tail : SFunc.RunExact fs s (St b [w] M G) g o) :
    SFunc.RunExact fs s (St b [w] M (G+c)) f o := by
  induction n generalizing f c with
  | zero => simp [route] at ok
  | succ n ih =>
    unfold route at ok
    split at ok
    all_goals simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true] at ok
    all_goals rename_i heq; cases Nat.succ.inj heq
    · rw [← Nat.sub_add_cancel ok.1]
      exact rx_dest (ih ok.2)
    · obtain ⟨⟨rfl,cost⟩,ok⟩ := ok
      rw [← Nat.sub_add_cancel cost]
      refine rx_dup1 (by wroom) (rx_push rfl (by wroom)
        (rx_gt rfl (by wroom) (rx_push rfl (by wroom) ?_)))
      split at ok
      · exact rx_bz (by assumption) (ih ok)
      · exact rx_bs (by assumption) (ih ok)
    · obtain ⟨⟨rfl,cost⟩,ok⟩ := ok
      rw [← Nat.sub_add_cancel cost]
      refine rx_dup1 (by wroom) (rx_push rfl (by wroom)
        (rx_eq rfl (by wroom) (rx_push rfl (by wroom) ?_)))
      split at ok
      · exact rx_btz (by assumption) (ih ok)
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        rw [ok.1,ok.2]
        exact rx_branchTo_succ (by assumption) target tail

end Blanc.Lift.FlatSafeOwner.Live
