import FlatV.BuildState
import FlatV.InitRowFields
import Blanc.Lift.WalkKitSupport

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {P : Outcome → Prop}

private def Part (src dst : SFunc) : Prop :=
  ∀ {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {k : B256} {S : List B256} {P : Outcome → Prop},
    CoveredFork s.benvStat.fork → s.isStatic = false → M.size = 2976 → Pinned b →
    S.length ≤ 30 → 28000 ≤ G →
    (∀ c g, Pinned c → G ≤ g+25000 →
      Reaches prog s (St c (k :: Nat.toB256 1440 :: S) M g) dst P) →
    Reaches prog s (St b (k :: Nat.toB256 1440 :: S) M G) src P

/-- All four packed writes have the same gas bound. Only the memory
offset, the exponent charge and the length of the masking code vary. -/
local macro "packed_part " i:num " expfee " c:num " maskops " n:num : tactic => `(tactic|
  (intro s b M G k S P fork write size pin room gas rest
   have shift := fork.rules_shifts
   have push := fork.rules_push0
   fpay 110
   fwalk 3
   fread $i memsz 2976
   fwalk 5
   fby rx_exp' (c := $c) rfl (by wroom)
   fwalk 1
   refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
   fpay 90
   fwalk $n
   refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
   fpay 2
   fwalk 1
   refine rest _ _ ?_ (by omega)
   unfold Pinned; rw [hash_store,hash_load]; exact pin))

private theorem scope : Part scopeWrite startWrite := by packed_part 1504 expfee 10 maskops 20
private theorem startField : Part startWrite heightWrite := by packed_part 1536 expfee 60 maskops 20
private theorem height : Part heightWrite rightsWrite := by packed_part 1568 expfee 60 maskops 12
private theorem rights : Part rightsWrite metadata := by packed_part 1600 expfee 60 maskops 12

theorem build_fields {k : B256} (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 2976) (pin : Pinned b) (room : S.length ≤ 30) (gas : 150000 ≤ G)
    (rest : ∀ c g, Pinned c → G ≤ g+145000 →
      Reaches prog s (St c (k :: Nat.toB256 1440 :: S) M g) metadata P) :
    Reaches prog s (St b (k :: Nat.toB256 1440 :: S) M G) keyWrites P := by
  have push := fork.rules_push0
  fpay 32
  fwalk 3
  fread 1440 memsz 2976
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 32
  fwalk 3
  fread 1472 memsz 2976
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  refine scope fork write size ?_ room (by omega) ?_
  · unfold Pinned; rw [hash_store,hash_store]; exact pin
  intro c g pin cost
  refine startField fork write size pin room (by omega) ?_
  intro c g pin cost
  refine height fork write size pin room (by omega) ?_
  intro c g pin cost
  refine rights fork write size pin room (by omega) ?_
  intro c g pin cost
  exact rest c g pin (by omega)

end Blanc.Lift.Init.Member
