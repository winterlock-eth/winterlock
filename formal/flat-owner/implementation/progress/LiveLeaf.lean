import FlatV.LiveSpent
import FlatV.RowEra

/-! Forward walks of the small internal functions that touch neither
memory nor storage writes: `era()`, `_genesisRow`, `_current`. -/
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `era()` (entry 112): one storage read. -/
theorem era_fwd (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 1000) (gas : 2200 ≤ G) :
    Reaches prog s (St b (tag :: S) M G) t_03e4_c112 (Leaf1 M S G 2200) := by
  have push := fork.rules_push0
  unfold t_03e4_c112
  fpay 6
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun g1 _ _ => ?_
  fpay 60
  fwalk 7
  refine Reaches.branchTo_cases (g := t_03fd_c2) rfl (fun _ => ?_) (fun _ => ?_)
  · unfold t_03fa_c112 t_03fd_c2
    fwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩
  · unfold t_03fd_c2
    fwalk 2
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- Entry 32's tail of `_genesisRow`: the third conjunct reads slot 0. -/
private theorem genesisTail {c x e z : B256} (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 1000)
    {G0 : Nat} (gas : G ≤ G0) (gas' : G0 ≤ G + 100) (enough : 2250 ≤ G) :
    Reaches prog s (St b (c :: x :: e :: z :: tag :: S) M G) t_1e10_c32 (Leaf1 M S G0 2350) := by
  have push := fork.rules_push0
  unfold t_1e10_c32
  fpay 40
  fwalk 4
  refine Reaches.branchTo_cases (g := t_0460_c3) rfl (fun _ => ?_) (fun _ => ?_)
  · unfold t_1e17_c32
    fwalk 3
    refine Reaches.sload fork (by omega) (by wroom) fun g1 _ _ => ?_
    fpay 60
    fwalk 10
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩
  · unfold t_0460_c3
    fpay 30
    fwalk 6
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- `_genesisRow(row, e)` (entry 174). -/
theorem genesisRow_fwd {e z : B256} (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 1000)
    (gas : 2350 ≤ G) :
    Reaches prog s (St b (e :: z :: tag :: S) M G) t_1de5_c174 (Leaf1 M S G 2350) := by
  have push := fork.rules_push0
  unfold t_1de5_c174
  fpay 50
  fwalk 9
  refine Reaches.branchTo_cases (g := t_1e10_c32) rfl (fun _ => ?_) (fun _ => ?_)
  · unfold t_1e01_c174
    fpay 20
    fwalk 6
    exact genesisTail fork room (by omega) (by omega) (by omega)
  · exact genesisTail fork room (by omega) (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `Profiles.builtinId(code)` (entry 205). -/
theorem builtinId_fwd {c : B256} (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 1000) (gas : 150 ≤ G) :
    Reaches prog s (St b (c :: tag :: S) M G) t_37f6_c205 (Leaf1 M S G 150) := by
  have push := fork.rules_push0
  unfold t_37f6_c205
  fpay 50
  fwalk 8
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · unfold t_3803_c205
    fpay 40
    fwalk 6
    refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
    · unfold t_380e_c205
      fpay 50
      fwalk 2
      refine Reaches.jump (g := t_0a22_c11) rfl ?_
      unfold t_0a22_c11
      fwalk 5
      exact Reaches.ret ⟨_, _, _, rfl, by omega⟩
    · unfold t_3833_c205
      fpay 50
      fwalk 3
      refine Reaches.jump (g := t_0a22_c11) rfl ?_
      unfold t_0a22_c11
      fwalk 5
      exact Reaches.ret ⟨_, _, _, rfl, by omega⟩
  · unfold t_3859_c205
    fpay 30
    fwalk 6
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
