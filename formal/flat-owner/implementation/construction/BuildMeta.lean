import FlatV.BuildState
import FlatV.InitRowFields
import FlatV.InitRowEvents
import Blanc.Lift.WalkKitSupport

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {P : Outcome → Prop}

theorem build_meta {k : B256} (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 2976) (pin : Pinned b) (room : S.length ≤ 26) (gas : 75000 ≤ G)
    (rest : ∀ c g, Pinned c → G ≤ g+72000 →
      Reaches prog s (St c (k :: Nat.toB256 2848 :: S) M g) rowEvents P) :
    Reaches prog s (St b (k :: Nat.toB256 1440 :: k :: Nat.toB256 2848 :: S) M G) metadata P := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  fpay 32
  fwalk 5
  fread 2880 memsz 2976
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 110
  fwalk 3
  fread 2912 memsz 2976
  fwalk 5
  fby rx_exp' (c := 10) rfl (by wroom)
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 90
  fwalk 20
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 110
  fwalk 4
  fread 2944 memsz 2976
  fwalk 5
  fby rx_exp' (c := 60) rfl (by wroom)
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 90
  fwalk 20
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 2
  fwalk 1
  refine rest _ _ ?_ (by omega)
  unfold Pinned; simp only [hash_store,hash_load]; exact pin

end Blanc.Lift.Init.Member
