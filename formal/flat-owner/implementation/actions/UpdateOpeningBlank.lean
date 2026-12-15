import FlatV.LiveRowEpoch

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b before : Devm} {M : Mem} {start G z : Nat}
    {tag dst flag : B256} {S : List B256}

def TargetOut (before : Devm) (start : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (c : Devm) (m : Mem) (g j : Nat), start ≤ g+40000 ∧ c.state = before.state ∧
    (j = 1088 ∨ j = 1408) ∧ m.size = j+320 ∧ o = .returned (St c (Nat.toB256 j :: S) m g)

local macro "storeBlank " j:num "," n:num "," c:num "," sz:term : tactic => `(tactic|
  fby rx_mstoreN (i' := $j) (n := $n) (c := $c) rfl
    (by have h := $sz; simp only [Mem.size_write_word_at,h]; decide) rfl rfl)

private theorem stale (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1408) (room : Room M 1408 0)
    (same : b.state = before.state) (stack : S.length ≤ 40)
    (gas : 1000 ≤ G) (spent : start ≤ G+39000) :
    Reaches prog s (St b (Nat.toB256 1088 :: Nat.toB256 z :: tag :: S) M G)
      t_09da_c7 (TargetOut before start S) := by
  have push := fork.rules_push0
  fpay 700
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) room.free (by wroom)
  fwalk 4
  fby rx_mstoreN (i' := 64) (n := 1408) (c := 3) rfl size rfl rfl
  fwalk 6
  storeBlank 1536, 1408, 19, size
  fwalk 5
  storeBlank 1568, 1568, 6, size
  fwalk 5
  storeBlank 1600, 1600, 7, size
  fwalk 5
  storeBlank 1632, 1632, 6, size
  fwalk 5
  storeBlank 1664, 1664, 6, size
  fwalk 5
  storeBlank 1696, 1696, 6, size
  fwalk 1
  storeBlank 1408, 1728, 3, size
  fwalk 5
  storeBlank 1440, 1728, 3, size
  fwalk 5
  storeBlank 1472, 1728, 3, size
  fwalk 6
  storeBlank 1504, 1728, 3, size
  fwalk 1
  fby rx_jump (j := 6) (g := t_082b_c6) rfl
  fwalk 5
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,_,1408,?_,same,Or.inr rfl,?_,rfl⟩
  · omega
  · simp only [Mem.size_write_word_at,size]; decide

theorem chooseTarget (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1408) (room : Room M 1408 0)
    (same : b.state = before.state) (stack : S.length ≤ 40)
    (gas : 2000 ≤ G) (spent : start ≤ G+38000) :
    Reaches prog s (St b (dst :: flag :: Nat.toB256 1088 :: Nat.toB256 z :: tag :: S) M G)
      (.branchTo t_09da_c7 8) (TargetOut before start S) := by
  fpay 80
  by_cases zero : flag = 0
  · fby rx_btz zero
    exact stale fork size room same stack (by omega) (by omega)
  fby rx_branchTo_succ (j := 8) zero rfl
  fwalk 4
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,_,_,1088,by omega,same,Or.inl rfl,size,rfl⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
