import FlatV.LiveRowEpoch
import FlatV.LiveRowWrite

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b before : Devm} {M : Mem} {start G z f : Nat}
    {tag dst flag : B256} {S : List B256}

def TargetOut (before : Devm) (start f : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (c : Devm) (m : Mem) (g j : Nat), start ≤ g+40000 ∧ c.state = before.state ∧
    (j = f ∨ j = f+320) ∧ m.size = j+320 ∧ o = .returned (St c (Nat.toB256 j :: S) m g)

/-- Forget the contents of intermediate writes. The inverse theorem recovers
the fields from the actual execution once the allocation is complete. -/
theorem storeSize {i v : B256} {n j u : Nat} {t : SFunc} {P : Outcome → Prop}
    (sz : M.size = n) (offset : i.toNat = j) (aligned : n % 32 = 0)
    (position : j % 32 = 0) (endWord : j+32 ≤ 81920) (near : j+32 ≤ n+672)
    (result : max n (j+32) = u) (gas : 300 ≤ G)
    (k : ∀ (m : Mem) g, G ≤ g+300 → m.size = u →
      Reaches prog s (St b S m g) t P) :
    Reaches prog s (St b (i :: v :: S) M G) (.next (.reg .mstore) t) P :=
  row_store (pad := 0) sz offset aligned position (by decide) endWord near result gas
    (fun g left size => k _ g left size)

macro "moveSized " prev:ident " -> " next:ident " atIndex " i:term " withSize " n:term : tactic =>
  `(tactic| refine storeSize (j := $i) (u := $n) $prev
    (by onorm <;> omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) fun _ _ _ $next => ?_)

private theorem stale (fork : CoveredFork s.benvStat.fork)
    (layout : f ≤ 4096 ∧ f%32 = 0) (size : M.size = f+320) (room : Room M (f+320) 0)
    (same : b.state = before.state) (stack : S.length ≤ 40)
    (gas : 5000 ≤ G) (spent : start ≤ G+35000) :
    Reaches prog s (St b (Nat.toB256 f :: Nat.toB256 z :: tag :: S) M G)
      t_0a04_c8 (TargetOut before start f S) := by
  have high : f ≤ 4096 := by omega
  have align : f%32 = 0 := by omega
  clear layout
  have push := fork.rules_push0
  fpay 40
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size (by omega) (by omega) room.free (by wroom)
  fwalk 4
  moveSized size -> a0 atIndex 64 withSize (f+320)
  fpay 40
  fwalk 6
  moveSized a0 -> a1 atIndex (f+448) withSize (f+480)
  fpay 40
  fwalk 5
  moveSized a1 -> a2 atIndex (f+480) withSize (f+512)
  fpay 40
  fwalk 5
  moveSized a2 -> a3 atIndex (f+512) withSize (f+544)
  fpay 40
  fwalk 5
  moveSized a3 -> a4 atIndex (f+544) withSize (f+576)
  fpay 40
  fwalk 5
  moveSized a4 -> a5 atIndex (f+576) withSize (f+608)
  fpay 40
  fwalk 5
  moveSized a5 -> a6 atIndex (f+608) withSize (f+640)
  fpay 40
  fwalk 1
  moveSized a6 -> a7 atIndex (f+320) withSize (f+640)
  fpay 40
  fwalk 5
  moveSized a7 -> a8 atIndex (f+352) withSize (f+640)
  fpay 40
  fwalk 5
  moveSized a8 -> a9 atIndex (f+384) withSize (f+640)
  fpay 40
  fwalk 6
  moveSized a9 -> a10 atIndex (f+416) withSize (f+640)
  fpay 40
  fwalk 1
  fby rx_jump (j := 7) (g := t_0855_c7) rfl
  fwalk 5
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,_,_,f+320,by omega,same,Or.inr rfl,a10,rfl⟩

theorem chooseTarget (fork : CoveredFork s.benvStat.fork)
    (layout : f ≤ 4096 ∧ f%32 = 0) (size : M.size = f+320) (room : Room M (f+320) 0)
    (same : b.state = before.state) (stack : S.length ≤ 40)
    (gas : 6000 ≤ G) (spent : start ≤ G+34000) :
    Reaches prog s (St b (dst :: flag :: Nat.toB256 f :: Nat.toB256 z :: tag :: S) M G)
      (.branchTo t_0a04_c8 9) (TargetOut before start f S) := by
  fpay 80
  by_cases zero : flag = 0
  · fby rx_btz zero
    exact stale fork layout size room same stack (by omega) (by omega)
  fby rx_branchTo_succ (j := 9) zero rfl
  fwalk 4
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,_,_,f,by omega,same,Or.inl rfl,size,rfl⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
