import Mathlib.Tactic.ClearExcept
import FlatV.LiveMemory
import FlatV.RowLookup

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b : Devm} {M : Mem} {G n j u pad : Nat} {S : List B256}
    {f : SFunc} {P : Outcome → Prop} {i v : B256}

/-- Keep the exact maximum after a bounded write, including a partial final word. -/
theorem row_store (sz : M.size = n) (offset : i.toNat = j) (aligned : n % 32 = 0)
    (position : (j + pad) % 32 = 0) (small : pad < 32) (endWord : j+32 ≤ 81920) (near : j+32 ≤ n+672)
    (result : max n (j+32+pad) = u) (gas : 300 ≤ G)
    (k : ∀ g, G ≤ g+300 → (M.write j v.toBytes).size = u →
      Reaches prog s (St b S (M.write j v.toBytes) g) f P) :
    Reaches prog s (St b (i :: v :: S) M G) (.next (.reg .mstore) f) P := by
  refine Reaches.write offset (by rwa [sz]) endWord (by rwa [sz]) gas fun g left => k g left ?_
  have extra : ceil32 (j+32) = j+32+pad := by
    unfold ceil32
    split <;> omega
  rw [Mem.size_write_word_at,sz,extra]
  simp only [Nat.max_def] at result
  split_ifs at * <;> omega

macro "rowMove " prev:ident " -> " next:ident " atIndex " i:term " withSize " n:term " padding " d:term : tactic =>
  `(tactic| refine row_store (pad := $d) (j := $i) (u := $n) $prev
    (by onorm <;> omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) fun _ _ $next => ?_)

macro "rowSpace " len:ident : tactic => `(tactic|
  (simp only [List.length_cons,List.length_set]
   clear * - $len
   omega))

theorem row_swap3 {o : Outcome} {x y z w : B256}
    (k : SFunc.RunExact prog s (St b (w :: y :: z :: x :: S) M G) f o) :
    SFunc.RunExact prog s (St b (x :: y :: z :: w :: S) M (G+3)) (.next (.reg (.swap 2)) f) o :=
  rx_swap (n := 2) rfl k

theorem row_swap4 {o : Outcome} {x y z w t : B256}
    (k : SFunc.RunExact prog s (St b (t :: y :: z :: w :: x :: S) M G) f o) :
    SFunc.RunExact prog s (St b (x :: y :: z :: w :: t :: S) M (G+3)) (.next (.reg (.swap 3)) f) o :=
  rx_swap (n := 3) rfl k

theorem row_swap5 {o : Outcome} {x y z w t u : B256}
    (k : SFunc.RunExact prog s (St b (u :: y :: z :: w :: t :: x :: S) M G) f o) :
    SFunc.RunExact prog s (St b (x :: y :: z :: w :: t :: u :: S) M (G+3)) (.next (.reg (.swap 4)) f) o :=
  rx_swap (n := 4) rfl k

end Blanc.Lift.FlatSafeOwner.Live
