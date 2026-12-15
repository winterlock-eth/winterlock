import FlatV.LiveCommitStores
import FlatV.LiveRowEpoch

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f n a group G : Nat} {S : List B256}

theorem increment {x : Nat} {tag : B256}
    (fork : CoveredFork s.benvStat.fork) (bound : x+1 < 2^64) (stack : S.length ≤ 32) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: tag :: S) M (G+59)) t_3546_c119
      (.returned (St b (Nat.toB256 (x+1) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 9
  refine rx_bs ?_ ?_
  · onorm
    omega
  owalk 7
  onorm
  rw [Nat.add_comm 1 x]
  exact rx_ret

private theorem ready {k : Nat} {u : Devm} {l ptr group z t : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f (1152+n)) (high : f+1152 ≤ 65536)
    (stack : S.length ≤ 10)
    (gas : 154000 ≤ G) (h : epochOf s b k + 1 < 2^64) (check : CheckAfter s u M f n a k)
    (same : epochOf s u k = epochOf s b k) :
    Reaches prog s (St u
      (Nat.toB256 (epochOf s b k + 1) :: Nat.toB256 0 :: Nat.toB256 (k+1) ::
       Nat.toB256 (epochOf s b k) :: Nat.toB256 k :: Nat.toB256 a :: l :: ptr :: group :: z :: t :: S) M G)
      t_1240_c59 (CommitDone S G 154000) := by
  rw [← same] at h ⊢
  exact commitStores fork write room high stack gas h check

theorem commit {l ptr z t : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f (1152+n)) (size : 96 ≤ M.size) (_near : f ≤ M.size+32)
    (high : f+1152 ≤ 65536) (al : M.size%32=0)
    (stack : S.length ≤ 10) (gas : 160000 ≤ G) (hg : group < 2^64)
    (nonwrap : epochOf s b (headSlot (sto b s.currentTarget 0 % 2^64) group) + 1 < 2^64)
    (check : CheckAfter s b M f n a (headSlot (sto b s.currentTarget 0 % 2^64) group)) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+160000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 a :: l :: ptr :: Nat.toB256 group :: z :: t :: S)
        M G) t_1202_c59 (.returned (St u S m g)) := by
  suffices done : Reaches prog s (St b (Nat.toB256 a :: l :: ptr :: Nat.toB256 group :: z :: t :: S)
      M G) t_1202_c59 (CommitDone S G 160000) by
    obtain ⟨_,⟨u,m,g,cost,rfl⟩,run⟩ := done
    exact ⟨u,m,g,cost,run⟩
  have push := fork.rules_push0
  have sz : M.size = M.size := rfl
  fpay 6
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 200
  fwalk 5
  rowScratch 0 capAt M.size alignAt al
  fwalk 4
  rowScratch 32 capAt M.size alignAt al
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (n := M.size) (c := 42) rfl rfl
    (by rowSize) al (by omega) rfl rfl (by wroom)
  fwalk 4
  rowScratch 0 capAt M.size alignAt al
  fwalk 2
  rowScratch 32 capAt M.size alignAt al
  fwalk 1
  fby rx_keccakN (i' := 0) (sz' := 64) (n := M.size) (c := 42) rfl rfl
    (by rowSize) al (by omega) rfl rfl (by wroom)
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 120
  fwalk 11
  onorm
  simp only [scratch,mask64,List.set,Nat.mod_eq_of_lt hg]
  fby rx_callRet rfl (increment fork nonwrap (by wroom))
  have wf := room.wf
  refine extendBudget ?_ (ready fork write ?_ high
    stack (by omega) nonwrap
    (((check.load _).load _).memory (by rowSize)) ?_)
  · omega
  · refine ⟨by mem_disch,?_,room.low,room.high⟩
    mem_simp
    exact room.free
  · simp only [epochOf,sto_afterSload]

end Blanc.Lift.FlatSafeOwner.Live
