import FlatV.LiveRowWrite
import FlatV.LiveCommitManager
import FlatV.EditLocate
import Blanc.Lift.WalkKitSupport

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b : Devm} {M : Mem} {ptr f G : Nat} {S : List B256} {P : Outcome → Prop}

private def Part (src dst : SFunc) : Prop :=
  ∀ {s : Sevm} {b : Devm} {M : Mem} {ptr G : Nat} {k : B256} {S : List B256} {P : Outcome → Prop},
    CoveredFork s.benvStat.fork → s.isStatic = false → ptr+192 ≤ M.size → M.size ≤ 100000 →
    M.size%32=0 → S.length ≤ 48 → 28000 ≤ G →
    (∀ c g, (∀ a, c.getCode a = b.getCode a) → G ≤ g+25000 →
      Reaches prog s (St c (k :: Nat.toB256 ptr :: S) M g) dst P) →
    Reaches prog s (St b (k :: Nat.toB256 ptr :: S) M G) src P

/-- All four packed writes use the same masked storage sequence. -/
local macro "packed_part " i:num " expfee " c:num : tactic => `(tactic|
  (intro s b M ptr G k S P fork write low high al stack gas rest
   have push := fork.rules_push0
   fpay 110
   fwalk 3
   fby rx_mloadN (i' := ptr+$i) (by onorm) rfl al (by omega) rfl (by wroom)
   fwalk 5
   fby rx_exp' (c := $c) rfl (by wroom)
   fwalk 1
   refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
   fpay 90
   fwalk 12
   refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
   fpay 2
   fwalk 1
   refine rest _ _ ?_ (by omega)
   intro a
   simp only [code_store,code_load]))

private theorem scope : Part scopeWrite startWrite := by packed_part 64 expfee 10
private theorem startField : Part startWrite heightWrite := by packed_part 96 expfee 60
private theorem height : Part heightWrite rightsWrite := by packed_part 128 expfee 60
private theorem rights : Part rightsWrite metadata := by packed_part 160 expfee 60

theorem fields {k : B256} (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (low : ptr+192 ≤ M.size) (high : M.size ≤ 100000) (al : M.size%32=0)
    (stack : S.length ≤ 48) (gas : 150000 ≤ G)
    (rest : ∀ c g, (∀ a, c.getCode a = b.getCode a) → G ≤ g+145000 →
      Reaches prog s (St c (k :: Nat.toB256 ptr :: S) M g) metadata P) :
    Reaches prog s (St b (k :: Nat.toB256 ptr :: S) M G) keyWrites P := by
  have push := fork.rules_push0
  fpay 32
  fwalk 3
  fby rx_mloadN (i' := ptr) (by onorm) rfl al (by omega) rfl (by wroom)
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 32
  fwalk 3
  fby rx_mloadN (i' := ptr+32) (by onorm) rfl al (by omega) rfl (by wroom)
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  refine scope fork write low high al stack (by omega) ?_
  intro c g cg cost
  refine startField fork write low high al stack (by omega) ?_
  intro d h dh paid
  refine height fork write low high al stack (by omega) ?_
  intro u j uj spent
  refine rights fork write low high al stack (by omega) ?_
  intro v l vl used
  refine rest v l ?_ (by omega)
  intro a
  rw [vl,uj,dh,cg,code_store,code_store]

theorem tags {k : B256} (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (low : f+128 ≤ M.size) (high : M.size ≤ 100000) (al : M.size%32=0)
    (stack : S.length ≤ 46) (gas : 75000 ≤ G)
    (rest : ∀ c g, (∀ a, c.getCode a = b.getCode a) → G ≤ g+72000 →
      Reaches prog s (St c (k :: Nat.toB256 f :: S) M g) events P) :
    Reaches prog s (St b (k :: Nat.toB256 ptr :: k :: Nat.toB256 f :: S) M G) metadata P := by
  have push := fork.rules_push0
  fpay 32
  fwalk 5
  fby rx_mloadN (i' := f+32) (by onorm) rfl al (by omega) rfl (by wroom)
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 110
  fwalk 3
  fby rx_mloadN (i' := f+64) (by onorm) rfl al (by omega) rfl (by wroom)
  fwalk 5
  fby rx_exp' (c := 10) rfl (by wroom)
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 90
  fwalk 12
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 110
  fwalk 4
  fby rx_mloadN (i' := f+96) (by onorm) rfl al (by omega) rfl (by wroom)
  fwalk 5
  fby rx_exp' (c := 60) rfl (by wroom)
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 90
  fwalk 12
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 2
  fwalk 1
  refine rest _ _ ?_ (by omega)
  intro a
  simp only [code_store,code_load]

end Blanc.Lift.FlatSafeOwner.Live.Update
