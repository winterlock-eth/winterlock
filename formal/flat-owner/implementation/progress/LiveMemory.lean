import FlatV.BuildWalk

namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f : SFunc} {G : Nat} {P : Outcome → Prop}

theorem write_ge (aligned : M.size % 32 = 0) (j : Nat) (v : B256) :
    M.size ≤ (M.write j v.toBytes).size := by
  rw [Mem.size_write_of_size rfl aligned (B256.length_toBytes v)]
  exact memExtSize_le aligned _ _

theorem write_aligned (aligned : M.size % 32 = 0) (j : Nat) (v : B256) :
    (M.write j v.toBytes).size % 32 = 0 := by
  rw [Mem.size_write_of_size rfl aligned (B256.length_toBytes v)]
  exact memExtSize_32 aligned _ _

private theorem growth {x y : Nat} (high : x ≤ 2048) (near : x ≤ y+21) :
    3 + (3*x + x^2/512 - (3*y + y^2/512)) ≤ 300 := by
  by_cases le : x ≤ y
  · have h := Nat.mul_le_mul le le
    simp only [Nat.pow_two]; omega
  have sq := Nat.mul_le_mul near near
  simp only [Nat.add_mul,Nat.mul_add] at sq
  simp only [Nat.pow_two]
  omega

theorem write_cost {n j : Nat} (aligned : n % 32 = 0)
    (endWord : j+32 ≤ 65536) (near : j+32 ≤ n+672) :
    3 + (calculateMemoryGasCost (memExtSize n j 32) - calculateMemoryGasCost n) ≤ 300 := by
  by_cases inside : j+32 ≤ n
  · rw [memExtSize_of_le aligned inside,Nat.sub_self]; decide
  unfold calculateMemoryGasCost
  apply growth
  all_goals
    unfold memExtSize ceilDiv
    simp only [Nat.max_def]
    split_ifs <;> omega

/-- A word access adding at most 21 words in the first 64 KiB. Includes
the quadratic memory expansion charge even for a non-aligned offset. -/
theorem Reaches.write {i v : B256} {j : Nat} (offset : i.toNat = j)
    (aligned : M.size % 32 = 0) (endWord : j+32 ≤ 65536) (near : j+32 ≤ M.size+672)
    (gas : 300 ≤ G)
    (k : ∀ g, G ≤ g+300 → Reaches fs s (St b S (M.write j v.toBytes) g) f P) :
    Reaches fs s (St b (i :: v :: S) M G) (.next (.reg .mstore) f) P := by
  have hc := write_cost aligned endWord near
  refine Reaches.pay _ (hc.trans gas) fun g eq => ?_
  exact Reaches.back (fun _ h => rx_mstoreN offset rfl rfl rfl h) (k g (by omega))

end Blanc.Lift.Forward
